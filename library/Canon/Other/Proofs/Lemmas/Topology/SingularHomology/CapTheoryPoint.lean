import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.CapTheoryPiece
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.ManifoldLocal

/-!
# The cone of capping at a point

At a point `x` of the open set carrying the twist, on a convex piece, cochains that are cocycles
near `x` are, up to coboundaries, multiples of a potential, and twisted chains are, up to null
ones, multiples of the potential capped with the chain, when that chain is a local generator at
`x`. So the cone of capping is acyclic at `x`, and on a compact manifold with boundary everywhere.

## Main results

* `Canon.EdgeTwist.isAcyclicOn_singleton_of_isLocalGenerator`
* `Canon.EdgeTwist.capTheory_isAcyclicOn_univ_of_isLocalGenerator`
-/

noncomputable section

open Finsupp Set Filter Topology

namespace Canon

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R] {W B : Set X} {n : ℕ} {x : X}

/-- In one degree, a chain of all degrees avoiding a point is a chain avoiding it. -/
lemma degreePart_mem_awayChains (hx : x ∈ W) {u : TotalChains W R}
    (hu : u ∈ offChains R W B {x}) (j : ℕ) :
    degreePart j u ∈ awayChains R (Subtype.val ⁻¹' B) {(⟨x, hx⟩ : W)} j := by
  rw [mem_awayChains_iff]
  intro σ hσ
  exact (hu (a := ⟨j, σ⟩) (by simpa [degreePart, lcomapDomain] using hσ)).imp
    (fun h y hy e ↦ h hy (show (y : X) = x by rw [mem_singleton_iff.1 e])) id

/-- A chain of one degree avoiding a point avoids it among chains of all degrees. -/
lemma inclDegree_mem_offChains (hx : x ∈ W) {j : ℕ} {c : TwistedChains W R j}
    (hc : c ∈ awayChains R (Subtype.val ⁻¹' B) {(⟨x, hx⟩ : W)} j) :
    inclDegree j c ∈ offChains R W B {x} := by
  classical
  intro p hp
  obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 (mapDomain_support hp)
  exact ((mem_awayChains_iff.1 hc) σ hσ).imp
    (fun h y hy e ↦ h hy (Subtype.ext (mem_singleton_iff.1 e))) id

/-- A chain of all degrees is the sum of its parts. -/
lemma exists_eq_sum_degreePart {Y : Type} [TopologicalSpace Y] (u : TotalChains Y R) :
    ∃ M, ∀ M' ≥ M, u = ∑ k ∈ Finset.range M', inclDegree k (degreePart k u) := by
  induction u using Finsupp.induction_linear with
  | zero => exact ⟨0, fun _ _ ↦ by simp⟩
  | add a b ha hb =>
    obtain ⟨M, hM⟩ := ha
    obtain ⟨N, hN⟩ := hb
    refine ⟨max M N, fun M' h ↦ ?_⟩
    simp only [map_add, Finset.sum_add_distrib, ← hM M' (le_of_max_le_left h),
      ← hN M' (le_of_max_le_right h)]
  | single p a =>
    obtain ⟨m, σ⟩ := p
    refine ⟨m + 1, fun M' h ↦ ?_⟩
    rw [show single (⟨m, σ⟩ : AnySimplex Y) a = inclDegree m (single σ a) by simp [inclDegree],
      Finset.sum_eq_single m (fun k _ hk ↦ by
        rw [degreePart_inclDegree_of_ne (Ne.symm hk), map_zero])
        (fun hm ↦ absurd (Finset.mem_range.2 (by omega)) hm), degreePart_inclDegree]

/-- Evaluating a linear functional through its values on simplices. -/
lemma linearCombination_apply_single {Y : Type} [TopologicalSpace Y] {k : ℕ}
    (L : TwistedChains Y R k →ₗ[R] R) (c : TwistedChains Y R k) :
    linearCombination R (fun σ ↦ L (single σ 1)) c = L c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single σ a =>
    rw [← smul_single_one σ a, map_smul, map_smul, linearCombination_single, one_smul]

namespace EdgeTwist

variable (θ : EdgeTwist W R) {μ : TwistedChains X R (n + 1)}

lemma totalCap_smul (N : ℕ) (a : R) (Φ : AnySimplex W → R) :
    θ.totalCap (X := X) N (a • Φ) = a • θ.totalCap N Φ := by
  refine LinearMap.ext fun c ↦ ?_
  simp only [totalCap_apply, LinearMap.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← map_smul, ← LinearMap.smul_apply, ← map_smul]
  rfl

/-- The defect is affine in the candidate primitive. -/
lemma coneDefect_add_smul (c : (AnySimplex W → R) × TotalChains W R) (ψ g : AnySimplex W → R)
    (b : R) (y : TotalChains W R) (r : ℕ) :
    θ.coneDefect μ c (ψ + b • g, y) r =
      θ.coneDefect μ c (ψ, 0) r + b • θ.coneDefect μ 0 (g, 0) r - θ.totalBoundary y := by
  simp only [coneDefect, coneSeq, map_add, map_smul, totalCap_add, totalCap_smul,
    LinearMap.add_apply, LinearMap.smul_apply, Finset.sum_add_distrib, ← Finset.smul_sum,
    Prod.fst_zero, Prod.snd_zero, map_zero, totalCap_zero, LinearMap.zero_apply,
    Finset.sum_const_zero, zero_add, smul_sub, smul_zero]
  abel

section Point

variable {V : Set W} {v : V → Rˣ}

open scoped Classical in
/-- The cochain of degree zero of a potential of the inverse twist on a piece. -/
def potentialCochain (v : V → Rˣ) (σ : SingularSimplex W 0) : R :=
  if h : σ (simplexVertex 0) ∈ V then (v ⟨_, h⟩ : R) else 0

/-- Capping a chain of the piece with the potential weights it. -/
lemma cap_potentialCochain (v : V → Rˣ) (c : TwistedChains V R (n + 1)) :
    θ.cap (Nat.zero_add (n + 1)) (potentialCochain v)
        (restrictChain R W (n + 1)
          (pushTwisted R ((subtypeInclusion W).comp (subtypeInclusion V)) (n + 1) c)) =
      pushTwisted R (subtypeInclusion V) (n + 1) (weightChains v (n + 1) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single σ a =>
    rw [pushTwisted_single, show ((subtypeInclusion W).comp (subtypeInclusion V)).comp σ =
      inclSimplex W ((subtypeInclusion V).comp σ) from rfl, restrictChain_incl,
      ← smul_single_one _ a, map_smul, cap_single, weightChains_single, pushTwisted_single,
      ← smul_single_one _ (a * _), ← smul_smul]
    congr 1
    have hback : (simplexVertex : Fin (n + 1 + 1) → ClosedSimplex (n + 1)) ∘
        backIndex (Nat.zero_add (n + 1)) = simplexVertex :=
      funext fun j ↦ congrArg simplexVertex (Fin.ext (by simp [backIndex]))
    rw [hback, realize_single, show affineSimplex (simplexVertex : Fin (n + 1 + 1) →
        ClosedSimplex (n + 1)) = ContinuousMap.id _ from
        ContinuousMap.ext affineSimplex_simplexVertex, ContinuousMap.comp_id, height_zero,
      Units.val_one, one_smul, one_smul]
    congr 1
    have h : (((subtypeInclusion V).comp σ).comp (affineSimplex
        (simplexVertex ∘ frontIndex (Nat.zero_le (n + 1))))) (simplexVertex 0) =
        (σ (simplexVertex 0) : W) := by
      simp [affineSimplex_vertex, frontIndex]
      rfl
    rw [potentialCochain, dif_pos (by rw [h]; exact Subtype.prop _)]
    exact congrArg (fun p ↦ (v p : R)) (Subtype.ext h)

variable [T2Space X] [CompactSpace X]

omit [CompactSpace X] in
/-- The chain side of the computation at a point: a generator of the classes of all degrees, at a
late stage. -/
theorem exists_sub_smul_mem_offChains (hμ : (EdgeTwist.trivial X R).boundary n μ ∈
    twistedWithin R B n) (hW : IsOpen W) (hV : IsOpen V) (hx : x ∈ W) (hxV : (⟨x, hx⟩ : W) ∈ V)
    (hv : (θ.comap (subtypeInclusion V)).IsPotential univ v⁻¹)
    (hzero : ∀ d : TwistedChains V R 0,
      IsRelNull (Subtype.val ⁻¹' (Subtype.val ⁻¹' B)) {(⟨⟨x, hx⟩, hxV⟩ : V)} d)
    (hne : ∀ k, k ≠ n → IsRelAcyclicAbove R B {x} k) (hgen : IsLocalGenerator B x μ) :
    ∀ᶠ r in atTop,
      (∀ (a : R) (u : TotalChains W R), θ.totalBoundary u +
          a • θ.totalCap (n + 1) (extendDegree 0 (potentialCochain v)) (subdivisions μ r) ∈
            offChains R W B {x} → a = 0) ∧
      ∀ u : TotalChains W R, θ.totalBoundary u ∈ offChains R W B {x} →
        ∃ (b : R) (y : TotalChains W R), u - b • θ.totalCap (n + 1)
          (extendDegree 0 (potentialCochain v)) (subdivisions μ r) - θ.totalBoundary y ∈
            offChains R W B {x} := by
  classical
  let ι : C(V, X) := (subtypeInclusion W).comp (subtypeInclusion V)
  have hι : IsOpenEmbedding ι :=
    hW.isOpenEmbedding_subtypeVal.comp hV.isOpenEmbedding_subtypeVal
  let z : V := ⟨⟨x, hx⟩, hxV⟩
  have hzx : ι z = x := rfl
  filter_upwards [(EdgeTwist.trivial X R).eventually_iterate_subdivide_mem
    (U := fun b : Bool ↦ cond b (range ι) {x}ᶜ)
    (fun b ↦ by cases b <;> simp [hι.isOpen_range]) (fun y ↦ by
      by_cases hy : y = x
      · exact ⟨true, z, hzx.trans hy.symm⟩
      · exact ⟨false, hy⟩) μ] with r hr
  have hr' : subdivisions μ r ∈
      twistedWithin R (range ι) (n + 1) ⊔ twistedWithin R {x}ᶜ (n + 1) := by
    simp only [twistedWithin, ← supported_union]
    refine supported_mono ?_ hr
    rintro σ ⟨(_ | _), hb⟩
    exacts [Or.inr hb, Or.inl hb]
  obtain ⟨c₁, hc₁, c₂, hc₂, hcc⟩ := Submodule.mem_sup.1 hr'
  obtain ⟨g, rfl⟩ := exists_pushTwisted_eq_of_range hι.isEmbedding hc₁
  have hμr : IsRelNull B {x} (μ - subdivisions μ r) := by
    refine ⟨(EdgeTwist.trivial X R).iterateHomotopy (n + 1) r μ, ?_⟩
    have h := (EdgeTwist.trivial X R).boundary_iterateHomotopy r μ
    rw [← eq_sub_iff_add_eq] at h
    rw [show chainBoundary X R (n + 1) _ = _ from h]
    simpa [subdivisions, awayChains] using Submodule.mem_sup_right (S := twistedWithin R {x}ᶜ
      (n + 1))
      (subdivide_mem_within r hμ).2
  have hsub : IsRelNull B {x} (subdivisions μ r - pushTwisted R ι (n + 1) g) := by
    rw [← hcc, add_sub_cancel_left]
    exact isRelNull_of_mem (Submodule.mem_sup_left hc₂)
  have hgX : IsLocalGenerator B x (pushTwisted R ι (n + 1) g) :=
    (hgen.of_isRelNull_sub hμr).of_isRelNull_sub hsub
  have hgc : IsRelCycle (ι ⁻¹' B) {z} g := by
    refine mem_awayChains_of_pushTwisted ι hι ?_
    rw [image_singleton, hzx, chainBoundary_pushTwisted]
    exact hgX.isRelCycle
  have hg : IsLocalGenerator (Subtype.val ⁻¹' (Subtype.val ⁻¹' B)) z g :=
    (isLocalGenerator_pushTwisted_iff ι hι hgc).1 hgX
  set p := θ.cap (Nat.zero_add (n + 1)) (potentialCochain v)
    (restrictChain R W (n + 1) (subdivisions μ r)) with hpdef
  have hp : p - pushTwisted R (subtypeInclusion V) (n + 1) (weightChains (v⁻¹)⁻¹ (n + 1) g) ∈
      awayChains R (Subtype.val ⁻¹' B) {(⟨x, hx⟩ : W)} (n + 1) := by
    rw [inv_inv, hpdef, ← hcc, map_add, map_add, θ.cap_potentialCochain v g, add_sub_cancel_left]
    refine Submodule.mem_sup_left (θ.cap_mem_within _ _ fun σ hσ ↦ ?_)
    simp only [restrictChain, lcomapDomain, LinearMap.coe_mk, AddHom.coe_mk, Finset.mem_coe,
      comapDomain_support, Finset.mem_preimage] at hσ
    rintro _ ⟨t, rfl⟩ e
    exact hc₂ hσ ⟨t, rfl⟩ (congrArg Subtype.val (mem_singleton_iff.1 e))
  rw [θ.totalCap_extendDegree (Nat.zero_add (n + 1)), ← hpdef]
  refine ⟨fun a u h ↦ ?_, fun u hu ↦ ?_⟩
  · have h' := degreePart_mem_awayChains hx h (n + 1)
    rw [map_add, map_smul, degreePart_totalBoundary, degreePart_inclDegree] at h'
    refine eq_zero_of_smul_sub_boundary_mem_awayChains (θ := θ) hv hV hxV hg hp
      (y := -degreePart (n + 2) u) ?_
    rwa [map_neg, sub_neg_eq_add, add_comm (a • p)]
  have hcyc : ∀ j, θ.boundary j (degreePart (j + 1) u) ∈
      awayChains R (Subtype.val ⁻¹' B) {(⟨x, hx⟩ : W)} j := fun j ↦ by
    rw [← degreePart_totalBoundary]
    exact degreePart_mem_awayChains hx hu j
  obtain ⟨b, hb⟩ := exists_sub_smul_sub_boundary_mem_awayChains (θ := θ) hv hV hxV hg hp (hcyc n)
  have hdeg : ∀ k, ∃ y, degreePart k u - (if k = n + 1 then b else 0) •
      degreePart k (inclDegree (n + 1) p) - θ.boundary k y ∈
        awayChains R (Subtype.val ⁻¹' B) {(⟨x, hx⟩ : W)} k := by
    intro k
    by_cases hk : k = n + 1
    · subst hk
      obtain ⟨y, hy⟩ := hb
      exact ⟨y, by rwa [if_pos rfl, degreePart_inclDegree]⟩
    obtain _ | k := k
    · obtain ⟨y, hy⟩ := exists_sub_boundary_mem_awayChains_zero (θ := θ) hv hxV hzero
        (degreePart 0 u)
      exact ⟨y, by rwa [if_neg hk, zero_smul, sub_zero]⟩
    · obtain ⟨y, hy⟩ := exists_sub_boundary_mem_awayChains (θ := θ) hv hV hxV
        (IsRelAcyclicAbove.of_isOpenEmbedding (ContinuousMap.id V) IsOpenEmbedding.id ι hι
          (B := Subtype.val ⁻¹' (Subtype.val ⁻¹' B)) rfl (p := z)
          (hne k (by omega))) (hcyc k)
      exact ⟨y, by rwa [if_neg hk, zero_smul, sub_zero]⟩
  choose y hy using hdeg
  obtain ⟨M, hM⟩ := exists_eq_sum_degreePart u
  refine ⟨b, ∑ k ∈ Finset.range (max M (n + 2)), inclDegree (k + 1) (y k), ?_⟩
  have hP : b • inclDegree (n + 1) p = ∑ k ∈ Finset.range (max M (n + 2)),
      inclDegree k ((if k = n + 1 then b else 0) • degreePart k (inclDegree (n + 1) p)) := by
    rw [Finset.sum_eq_single (n + 1) (fun k _ hk ↦ by rw [if_neg hk, zero_smul, map_zero])
      (fun h ↦ absurd (Finset.mem_range.2 (by omega)) h), if_pos rfl, degreePart_inclDegree,
      map_smul]
  rw [hM _ (le_max_left M (n + 2)), hP, map_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  refine sum_mem fun k _ ↦ ?_
  rw [totalBoundary_inclDegree_succ, ← map_sub, ← map_sub]
  refine inclDegree_mem_offChains hx ?_
  simpa using hy k

end Point

variable [T2Space X] [CompactSpace X]

/-- The cone of capping is acyclic at a point where the chain is a local generator. -/
theorem isAcyclicOn_singleton_of_isLocalGenerator (hW : IsOpen W)
    (hμ : (EdgeTwist.trivial X R).boundary n μ ∈ twistedWithin R B n) (hconv : HasConvexNhds X)
    (hx : x ∈ W) (hxo : ¬IsOpen ({x} : Set X))
    (hne : ∀ k, k ≠ n → IsRelAcyclicAbove R B {x} k) (hgen : IsLocalGenerator B x μ) :
    (θ.capTheory μ hW hμ).IsAcyclicOn {x} := by
  classical
  rintro c ⟨hΦ, hδ, hev⟩
  obtain ⟨U, hU, hUδ⟩ := hδ x rfl
  obtain ⟨C, hCx, hC, hCW⟩ := exists_mem_nhds_isClosed_subset (hW.mem_nhds hx)
  obtain ⟨V₀, hV₀U, hV₀, hxV₀, hV₀conv⟩ := hconv x (U ∩ C) (inter_mem hU hCx)
  obtain ⟨q, hq, hqx⟩ : ∃ q ∈ V₀, q ≠ x := by
    by_contra h
    push Not at h
    exact hxo ((Set.eq_singleton_iff_unique_mem.2 ⟨hxV₀, h⟩ : V₀ = {x}) ▸ hV₀)
  set V : Set W := Subtype.val ⁻¹' V₀ with hVdef
  have hV : IsOpen V := hV₀.preimage continuous_subtype_val
  have hxV : (⟨x, hx⟩ : W) ∈ V := hxV₀
  have hVW : ∀ p : V₀, (p : X) ∈ W := fun p ↦ hCW (hV₀U p.2).2
  obtain ⟨m, C', hC', ⟨e₀⟩⟩ := hV₀conv
  let e₁ : V ≃ₜ V₀ :=
    { toFun := fun p ↦ ⟨p.1.1, p.2⟩
      invFun := fun p ↦ ⟨⟨p.1, hVW p⟩, p.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e := e₁.trans e₀
  let b₀ : V := ⟨⟨x, hx⟩, hxV⟩
  let i : C(V, W) := subtypeInclusion V
  let η := θ.inv.comap i
  let v := η.conePotential hC' e b₀
  let h := η.coneHomotopy hC' e b₀
  have hv : η.IsPotential univ v := η.isPotential_conePotential hC' e b₀
  have hw : (θ.comap i).IsPotential univ v⁻¹ := fun γ hγ ↦ by
    show θ.val (i.comp γ) = (v _)⁻¹ / (v _)⁻¹
    rw [inv_div_inv, ← inv_div, ← hv γ hγ]
    exact (inv_inv _).symm
  have : ContractibleSpace V := (show IsConvexPiece V from ⟨m, C', hC', ⟨e⟩⟩).contractibleSpace
    ⟨_, hxV⟩
  have hzero : ∀ d : TwistedChains V R 0,
      IsRelNull (Subtype.val ⁻¹' (Subtype.val ⁻¹' B)) {b₀} d :=
    isRelNull_zero_of_contractible (q := (⟨⟨q, hVW ⟨q, hq⟩⟩, hq⟩ : V))
      fun h ↦ hqx (congrArg (fun p : V ↦ (p : W).1) h)
  -- the cochains on the piece, and their primitive
  let φ : ∀ k, SingularSimplex V k → R := fun k τ ↦ c.1 ⟨k, i.comp τ⟩
  have hin : ∀ {k} (τ : SingularSimplex V k), range (i.comp τ) ⊆ V := by
    rintro k τ _ ⟨t, rfl⟩
    exact (τ t).2
  have hφ : ∀ k, η.coboundary k (φ k) = 0 := fun k ↦ by
    refine (θ.inv.coboundary_comap i (fun σ ↦ c.1 ⟨k, σ⟩)).trans (funext fun τ ↦ ?_)
    have h0 := hUδ ⟨k + 1, i.comp τ⟩ fun y hy ↦ (hV₀U (hin τ hy)).1
    rw [totalCoboundary_succ] at h0
    have hs : θ.inv.coboundary k ((-1 : R) ^ k • fun σ ↦ c.1 ⟨k, σ⟩) (i.comp τ) = 0 := h0
    rw [map_smul, Pi.smul_apply, smul_eq_mul] at hs
    simpa using ((isUnit_one.neg (α := R)).pow k).mul_right_eq_zero.1 hs
  let ψ : AnySimplex W → R := fun p ↦
    if hp : range p.2 ⊆ V then (-1 : R) ^ p.1 * linearCombination R (φ (p.1 + 1))
      (h p.1 (single ⟨fun t ↦ ⟨p.2 t, hp ⟨t, rfl⟩⟩, by fun_prop⟩ 1)) else 0
  have houtside : ∀ p : AnySimplex W, range p.2 ⊆ Subtype.val ⁻¹' Cᶜ → ¬range p.2 ⊆ V :=
    fun p hp hV' ↦ hp ⟨simplexVertex 0, rfl⟩ (hV₀U (hV' ⟨simplexVertex 0, rfl⟩)).2
  have hψ : ψ ∈ coneCochains R W := by
    refine ⟨fun y hy ↦ ⟨Cᶜ, hC.isOpen_compl.mem_nhds fun hyC ↦ hy (hCW hyC), fun p hp ↦
      dif_neg (houtside p hp)⟩, ?_⟩
    obtain ⟨N, hN⟩ := hΦ.2
    refine ⟨N, fun ⟨k, σ⟩ hp ↦ ?_⟩
    simp only [ψ]
    split_ifs
    · rw [show φ (k + 1) = 0 from funext fun τ ↦ hN ⟨k + 1, i.comp τ⟩ (by dsimp at hp ⊢; omega)]
      simp
    · rfl
  have hψV : ∀ {k} (τ : SingularSimplex V k),
      (-1 : R) ^ k * ψ ⟨k, i.comp τ⟩ = linearCombination R (φ (k + 1)) (h k (single τ 1)) :=
    fun {k} τ ↦ by
    simp only [ψ, dif_pos (hin τ), ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    rfl
  set a := φ 0 (ContinuousMap.const _ b₀)
  set g := extendDegree 0 (potentialCochain v) with hgdef
  have hg0 : ∀ τ : SingularSimplex V 0, g ⟨0, i.comp τ⟩ = v (τ (simplexVertex 0)) := fun τ ↦ by
    rw [hgdef, extendDegree_apply, potentialCochain, dif_pos (hin τ ⟨_, rfl⟩)]
    rfl
  have hgA : g ∈ coneCochains R W := by
    refine ⟨fun y hy ↦ ⟨Cᶜ, hC.isOpen_compl.mem_nhds fun hyC ↦ hy (hCW hyC), fun p hp ↦ ?_⟩,
      0, fun p hp ↦ extendDegree_apply_of_ne _ hp.ne'⟩
    obtain ⟨_ | k, σ⟩ := p
    · rw [hgdef, extendDegree_apply, potentialCochain, dif_neg]
      exact fun hσ ↦ hp ⟨simplexVertex 0, rfl⟩ (hV₀U hσ).2
    · exact extendDegree_apply_of_ne _ (Nat.succ_ne_zero k)
  have hlift : ∀ {k : ℕ} (σ : SingularSimplex W k), range σ ⊆ Subtype.val ⁻¹' V₀ →
      ∃ τ : SingularSimplex V k, i.comp τ = σ := fun σ hσ ↦
    ⟨⟨fun t ↦ ⟨σ t, hσ ⟨t, rfl⟩⟩, by fun_prop⟩, rfl⟩
  have hnear : c.1 - θ.inv.totalCoboundary (alternate ψ) - a • g ∈ totalZero R W {x} := by
    rintro y rfl
    refine ⟨V₀, hV₀.mem_nhds hxV₀, fun ⟨k, σ⟩ hσ ↦ ?_⟩
    obtain ⟨τ, rfl⟩ := hlift σ hσ
    obtain _ | k := k
    · rw [Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, totalCoboundary_zero, sub_zero, hg0,
        smul_eq_mul]
      have hb := congrArg (linearCombination R (φ 0)) (η.boundary_coneHomotopy_zero hC' e b₀
        (single τ 1))
      rw [η.linearCombination_boundary, hφ, map_sub, map_smul, linearCombination_single,
        linearCombination_single] at hb
      simp only [linearCombination_apply, Pi.zero_apply, mul_zero, Finsupp.sum_fun_zero, weightSum,
        smul_eq_mul, zero_mul, Finsupp.sum_single_index, one_mul] at hb
      show φ 0 τ - a * (v (τ (simplexVertex 0)) : R) = 0
      rw [mul_comm]
      exact hb.symm
    · rw [Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, totalCoboundary_succ,
        show g ⟨k + 1, i.comp τ⟩ = 0 from extendDegree_apply_of_ne _ (Nat.succ_ne_zero k),
        smul_zero, sub_zero]
      show φ (k + 1) τ - _ = 0
      rw [← congrFun (θ.inv.coboundary_comap i _) τ]
      simp only [alternate, LinearMap.coe_mk, AddHom.coe_mk, hψV]
      show φ (k + 1) τ - linearCombination R
        (fun ρ ↦ (linearCombination R (φ (k + 1)) ∘ₗ h k) (single ρ 1))
        (η.boundary k (single τ 1)) = 0
      rw [linearCombination_apply_single, LinearMap.comp_apply]
      have hb := congrArg (linearCombination R (φ (k + 1)))
        (η.boundary_coneHomotopy hC' e b₀ (single τ 1))
      rw [map_add, η.linearCombination_boundary, hφ, linearCombination_single, one_smul] at hb
      simpa [h, sub_eq_zero, linearCombination_apply] using hb.symm
  have hgδ : θ.inv.totalCoboundary (alternate g) ∈ totalZero R W {x} := by
    rintro y rfl
    refine ⟨V₀, hV₀.mem_nhds hxV₀, fun ⟨k, σ⟩ hσ ↦ ?_⟩
    obtain ⟨τ, rfl⟩ := hlift σ hσ
    rw [hgdef, alternate_extendDegree, pow_zero, one_smul, totalCoboundary_extendDegree]
    obtain rfl | hk := eq_or_ne k 1
    · rw [extendDegree_apply, ← congrFun (θ.inv.coboundary_comap i _) τ, coboundary_apply,
        Fin.sum_univ_two]
      have hf : ∀ j : Fin 2, potentialCochain v (i.comp (τ.face j)) =
          (v (τ (simplexVertex (j.succAbove 0))) : R) := fun j ↦ by
        rw [potentialCochain, dif_pos (hin _ ⟨_, rfl⟩)]
        exact congrArg (fun p : V ↦ (v p : R)) (congrArg τ (stdSimplex.map_vertex _ _))
      simp only [hf, show (0 : Fin 2).succAbove (0 : Fin 1) = 1 from rfl,
        show (1 : Fin 2).succAbove (0 : Fin 1) = 0 from rfl]
      rw [show θ.inv.comap i = η from rfl, hv.height_eq (subset_univ _), height_zero]
      simp [← Units.val_mul]
    · exact extendDegree_apply_of_ne _ hk
  -- the stages
  set A := fun r ↦ θ.coneDefect μ c (ψ, 0) r
  set P := fun r ↦ θ.totalCap (n + 1) g (subdivisions μ r)
  have hA : ∀ᶠ r in atTop, θ.totalBoundary (A r) + a • P r ∈ offChains R W B {x} := by
    filter_upwards [hev, θ.eventually_totalBoundary_totalCap (μ := μ) hW hψ.1,
      θ.eventually_totalCap_mem_offChains (μ := μ) (B := B) isClosed_singleton hnear]
      with r h1 h2 h3
    have hB : θ.totalCap n (alternate ψ)
        ((EdgeTwist.trivial X R).boundary n (subdivisions μ r)) ∈ offChains R W B {x} :=
      totalWithin_le_offChains (θ.totalCap_mem_within _ (boundary_subdivisions_mem hμ r))
    convert sub_mem (sub_mem h1 hB) h3.1 using 1
    simp only [A, P, coneDefect, map_sub, totalBoundary_totalBoundary, h2.1, totalCap_sub,
      totalCap_smul, LinearMap.sub_apply, LinearMap.smul_apply]
    abel
  have hchain := θ.exists_sub_smul_mem_offChains (v := v) hμ hW hV hx hxV hw hzero hne hgen
  have ha0 : a = 0 := by
    obtain ⟨r, hr, hr'⟩ := (hA.and hchain).exists
    exact hr'.1 a (A r) hr
  rw [ha0, zero_smul, sub_zero] at hnear
  simp only [ha0, zero_smul, add_zero] at hA
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.1 (((θ.eventually_coneDefect_succ (c := c) hW hμ hψ).and
    (θ.eventually_coneDefect_succ (μ := μ) (c := 0) hW hμ hgA)).and
    ((θ.eventually_totalCap_mem_offChains (μ := μ) (B := B) isClosed_singleton
      (alternate_mem_totalZero hnear)).and
    (θ.eventually_totalCap_mem_offChains (μ := μ) (B := B) isClosed_singleton
      (alternate_mem_totalZero (neg_mem hgδ)))))
  obtain ⟨r, hr, hrA, hrP⟩ := ((eventually_ge_atTop r₀).and (hA.and hchain)).exists
  obtain ⟨b, y, hy⟩ := hrP.2 (A r) hrA
  refine ⟨(ψ + b • g, y - b • θ.coneSeq μ (g, 0) r), add_mem hψ (Submodule.smul_mem _ b hgA),
    ?_, eventually_atTop.2 ⟨r, fun s hs ↦ ?_⟩⟩
  · rw [map_add, map_smul, map_add, map_smul, ← sub_sub]
    exact sub_mem hnear (Submodule.smul_mem _ b hgδ)
  induction s, hs using Nat.le_induction with
  | base =>
    rw [θ.coneDefect_add_smul c ψ g b]
    convert hy using 1
    simp only [A, coneDefect, coneSeq, Prod.fst_zero, Prod.snd_zero, map_zero, totalCap_zero,
      LinearMap.zero_apply, Finset.sum_const_zero, zero_add, map_sub, map_smul, smul_sub,
      smul_zero]
    abel
  | succ s hs ih =>
    obtain ⟨⟨hc, hg'⟩, hN, hgN⟩ := hr₀ s (hr.trans hs)
    rw [θ.coneDefect_add_smul c ψ g b] at ih ⊢
    have h1 := add_mem (totalWithin_le_offChains (K := {x}) (hc 0)) hN.2
    have h2 := add_mem (totalWithin_le_offChains (K := {x}) (hg' 0))
      (show θ.totalCap (n + 2) (alternate (Prod.fst (0 : (AnySimplex W → R) × TotalChains W R) -
        θ.inv.totalCoboundary (alternate g))) (stepHomotopy μ s) ∈ _ by
          rw [Prod.fst_zero, zero_sub]; exact hgN.2)
    rw [sub_add_cancel] at h1 h2
    convert add_mem (add_mem h1 (Submodule.smul_mem _ b h2)) ih using 1
    rw [smul_sub]
    abel

/-- On a compact manifold with boundary the cone is acyclic everywhere when the chain is a local
generator at the points of the open set. -/
theorem capTheory_isAcyclicOn_univ_of_isLocalGenerator {m : ℕ}
    {μ : TwistedChains X R (m + 2)} (hX : IsTopologicalManifoldWithBoundary (m + 2) X)
    (hW : IsOpen W) (hμ : (EdgeTwist.trivial X R).boundary (m + 1) μ ∈
      twistedWithin R (manifoldBoundary (m + 2) X) (m + 1))
    (hgen : ∀ x ∈ W, IsLocalGenerator (manifoldBoundary (m + 2) X) x μ) :
    (θ.capTheory μ hW hμ).IsAcyclicOn univ :=
  θ.capTheory_isAcyclicOn hW hμ hX.exists_local_coordinates
    (fun x hx ↦ θ.isAcyclicOn_singleton_of_isLocalGenerator hW hμ hX.hasConvexNhds hx
      (hX.not_isOpen_singleton x) (fun _ hk ↦ hX.isRelAcyclicAbove_singleton x hk) (hgen x hx))
    isCompact_univ

end EdgeTwist

end Canon
