import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.TwistedCap

/-!
# The total twisted complexes

Twisted chains and cochains in all degrees at once, and the cap product of a cochain of every
degree with a chain of one degree of the ambient space, with the formula for its boundary. This
keeps degrees out of arguments that are the same in each degree.
-/

noncomputable section

open Finsupp

namespace Canon

/-- The singular simplices of every dimension. -/
abbrev AnySimplex (X : Type) [TopologicalSpace X] : Type := Σ n : ℕ, SingularSimplex X n

/-- Chains of all degrees. -/
abbrev TotalChains (X : Type) [TopologicalSpace X] (R : Type) [CommRing R] : Type :=
  AnySimplex X →₀ R

/-- The total chains on simplices lying in a set. -/
def totalWithin (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] (A : Set X) :
    Submodule R (TotalChains X R) :=
  supported R R {p | Set.range p.2 ⊆ A}

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R] {n k m : ℕ}

/-- A chain of one degree among the chains of all degrees. -/
def inclDegree (n : ℕ) : TwistedChains X R n →ₗ[R] TotalChains X R :=
  Finsupp.lmapDomain R R (Sigma.mk n)

/-- The part of one degree of a chain of all degrees. -/
def degreePart (n : ℕ) : TotalChains X R →ₗ[R] TwistedChains X R n :=
  Finsupp.lcomapDomain (Sigma.mk n) sigma_mk_injective

lemma degreePart_inclDegree (c : TwistedChains X R n) : degreePart n (inclDegree n c) = c :=
  Finsupp.comapDomain_mapDomain _ sigma_mk_injective c

lemma degreePart_inclDegree_of_ne (h : m ≠ n) (c : TwistedChains X R m) :
    degreePart n (inclDegree m c) = 0 := by
  ext σ
  simp only [degreePart, inclDegree, lcomapDomain, LinearMap.coe_mk, AddHom.coe_mk,
    comapDomain_apply, lmapDomain_apply, coe_zero, Pi.zero_apply]
  refine mapDomain_of_notMem_range _ _ ?_
  rintro ⟨τ, hτ⟩
  exact h (congrArg Sigma.fst hτ)

/-- A chain lying in a set does so in every degree. -/
lemma inclDegree_mem_within {A : Set X} {c : TwistedChains X R n}
    (hc : c ∈ twistedWithin R A n) : inclDegree n c ∈ totalWithin R A := by
  classical
  intro p hp
  obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 (mapDomain_support hp)
  exact hc hσ

namespace EdgeTwist

variable (θ : EdgeTwist X R)

/-- The boundary of chains of all degrees. -/
def totalBoundary : TotalChains X R →ₗ[R] TotalChains X R :=
  linearCombination R fun p ↦ match p with
    | ⟨0, _⟩ => 0
    | ⟨n + 1, σ⟩ => inclDegree n (θ.boundary n (single σ 1))

lemma totalBoundary_inclDegree_succ (c : TwistedChains X R (n + 1)) :
    θ.totalBoundary (inclDegree (n + 1) c) = inclDegree n (θ.boundary n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single σ a =>
    rw [← smul_single_one σ a]
    simp only [map_smul]
    congr 1
    simp [totalBoundary, inclDegree]

lemma totalBoundary_inclDegree_zero (c : TwistedChains X R 0) :
    θ.totalBoundary (inclDegree 0 c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  | single σ a => simp [totalBoundary, inclDegree]

lemma totalBoundary_totalBoundary (c : TotalChains X R) :
    θ.totalBoundary (θ.totalBoundary c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  | single p a =>
    obtain ⟨n, σ⟩ := p
    have h : (single (⟨n, σ⟩ : AnySimplex X) a) = inclDegree n (single σ a) := by
      simp [inclDegree]
    rw [h]
    obtain _ | _ | n := n
    · simp [totalBoundary_inclDegree_zero]
    · simp [totalBoundary_inclDegree_succ, totalBoundary_inclDegree_zero]
    · simp [totalBoundary_inclDegree_succ, boundary_boundary]

/-- The coboundary on cochains of all degrees, adjoint to the boundary. -/
def totalCoboundary : (AnySimplex X → R) →ₗ[R] (AnySimplex X → R) where
  toFun Φ p := linearCombination R Φ (θ.totalBoundary (single p 1))
  map_add' Φ Ψ := funext fun p ↦ by
    simp [linearCombination_apply, Finsupp.sum, mul_add, Finset.sum_add_distrib]
  map_smul' a Φ := funext fun p ↦ by
    simp [linearCombination_apply, Finsupp.sum, Finset.mul_sum, mul_left_comm]

lemma totalCoboundary_zero (Φ : AnySimplex X → R) (σ : SingularSimplex X 0) :
    θ.totalCoboundary Φ ⟨0, σ⟩ = 0 := by
  simp [totalCoboundary, totalBoundary]

lemma totalCoboundary_succ (Φ : AnySimplex X → R) (σ : SingularSimplex X (n + 1)) :
    θ.totalCoboundary Φ ⟨n + 1, σ⟩ = θ.coboundary n (fun τ ↦ Φ ⟨n, τ⟩) σ := by
  simp [totalCoboundary, totalBoundary, inclDegree, coboundary, linearCombination_mapDomain,
    Function.comp_def]

lemma totalCoboundary_totalCoboundary (Φ : AnySimplex X → R) :
    θ.totalCoboundary (θ.totalCoboundary Φ) = 0 := by
  funext p
  have h : ∀ c, linearCombination R (θ.totalCoboundary Φ) c =
      linearCombination R Φ (θ.totalBoundary c) := by
    intro c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single q a =>
      rw [← smul_single_one q a, map_smul, map_smul, map_smul, linearCombination_single, one_smul]
      rfl
  change linearCombination R (θ.totalCoboundary Φ) (θ.totalBoundary (single p 1)) = 0
  rw [h, totalBoundary_totalBoundary, map_zero]

/-- The sign change of cochains in odd degrees. -/
def alternate : (AnySimplex X → R) →ₗ[R] (AnySimplex X → R) where
  toFun Φ p := (-1 : R) ^ p.1 * Φ p
  map_add' _ _ := funext fun _ ↦ mul_add _ _ _
  map_smul' _ _ := funext fun _ ↦ mul_left_comm _ _ _

lemma alternate_alternate (Φ : AnySimplex X → R) : alternate (alternate Φ) = Φ := by
  funext p
  simp [alternate, ← mul_assoc, ← mul_pow]

lemma alternate_totalCoboundary (Φ : AnySimplex X → R) :
    alternate (θ.totalCoboundary Φ) = -θ.totalCoboundary (alternate Φ) := by
  funext ⟨n, σ⟩
  obtain _ | n := n
  · simp [alternate, totalCoboundary_zero]
  · simp only [alternate, LinearMap.coe_mk, AddHom.coe_mk, totalCoboundary_succ, Pi.neg_apply,
      coboundary_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The cap product of a cochain of all degrees with a chain of degree `N` of the ambient space,
made inside the subset carrying the twist. -/
def totalCap {W : Set X} (θ : EdgeTwist W R) (N : ℕ) (Φ : AnySimplex W → R) :
    TwistedChains X R N →ₗ[R] TotalChains W R :=
  ∑ k : Fin (N + 1), inclDegree (N - (k : ℕ)) ∘ₗ
    θ.cap (show (k : ℕ) + (N - k) = N by omega) (fun σ ↦ Φ ⟨k, σ⟩) ∘ₗ restrictChain R W N

variable {W : Set X} (θ : EdgeTwist W R)

lemma totalCap_apply (N : ℕ) (Φ : AnySimplex W → R) (c : TwistedChains X R N) :
    θ.totalCap N Φ c = ∑ k : Fin (N + 1), inclDegree (N - (k : ℕ))
      (θ.cap (show (k : ℕ) + (N - k) = N by omega) (fun σ ↦ Φ ⟨k, σ⟩)
        (restrictChain R W N c)) := by
  simp [totalCap]

lemma totalCap_add (N : ℕ) (Φ Ψ : AnySimplex W → R) :
    θ.totalCap N (Φ + Ψ) = θ.totalCap N Φ + θ.totalCap N Ψ := by
  refine LinearMap.ext fun c ↦ ?_
  simp only [totalCap_apply, LinearMap.add_apply, ← Finset.sum_add_distrib, ← map_add]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← LinearMap.add_apply, ← map_add]
  rfl

lemma totalCap_neg (N : ℕ) (Φ : AnySimplex W → R) : θ.totalCap N (-Φ) = -θ.totalCap N Φ := by
  refine LinearMap.ext fun c ↦ ?_
  simp only [totalCap_apply, LinearMap.neg_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← map_neg, ← LinearMap.neg_apply]
  congr 2
  exact map_neg (θ.cap (show (k : ℕ) + (N - k) = N by omega)) (fun σ ↦ Φ ⟨k, σ⟩)

lemma totalCap_sub (N : ℕ) (Φ Ψ : AnySimplex W → R) :
    θ.totalCap N (Φ - Ψ) = θ.totalCap N Φ - θ.totalCap N Ψ := by
  rw [sub_eq_add_neg Φ, totalCap_add, totalCap_neg]
  exact (sub_eq_add_neg (θ.totalCap N Φ) (θ.totalCap N Ψ)).symm

/-- A cap product vanishes when the cochain does on the part of the space carrying the chain. -/
lemma totalCap_eq_zero {N : ℕ} {Φ : AnySimplex W → R} {A : Set X}
    (hΦ : ∀ p : AnySimplex W, Set.range p.2 ⊆ Subtype.val ⁻¹' A → Φ p = 0)
    {c : TwistedChains X R N} (hc : c ∈ twistedWithin R A N) : θ.totalCap N Φ c = 0 := by
  rw [totalCap_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [θ.cap_eq_zero _ (A := Subtype.val ⁻¹' A) (fun σ h ↦ hΦ ⟨k, σ⟩ h) ?_, map_zero]
  intro σ hσ
  simp only [restrictChain, lcomapDomain, LinearMap.coe_mk, AddHom.coe_mk, Finset.mem_coe,
    comapDomain_support, Finset.mem_preimage] at hσ
  rintro _ ⟨t, rfl⟩
  exact hc hσ ⟨t, rfl⟩

/-- A cap product lies where the chain does. -/
lemma totalCap_mem_within {N : ℕ} (Φ : AnySimplex W → R) {A : Set X}
    {c : TwistedChains X R N} (hc : c ∈ twistedWithin R A N) :
    θ.totalCap N Φ c ∈ totalWithin R (Subtype.val ⁻¹' A) := by
  rw [totalCap_apply]
  refine sum_mem fun k _ ↦ inclDegree_mem_within (θ.cap_mem_within _ _ fun σ hσ ↦ ?_)
  simp only [restrictChain, lcomapDomain, LinearMap.coe_mk, AddHom.coe_mk, Finset.mem_coe,
    comapDomain_support, Finset.mem_preimage] at hσ
  rintro _ ⟨t, rfl⟩
  exact hc hσ ⟨t, rfl⟩

/-- The boundary of a total cap product, for a cochain vanishing on the simplices in `O` and a
chain small with respect to `W` and `O`. -/
theorem totalBoundary_totalCap {N : ℕ} {O : Set X} (Φ : AnySimplex W → R)
    (hΦ : ∀ p : AnySimplex W, Set.range p.2 ⊆ Subtype.val ⁻¹' O → Φ p = 0)
    {c : TwistedChains X R (N + 1)}
    (hc : c ∈ twistedSmall R (fun b : Bool ↦ cond b W O) (N + 1)) :
    θ.totalBoundary (θ.totalCap (N + 1) Φ c) =
      θ.totalCap N (alternate Φ) ((EdgeTwist.trivial X R).boundary N c) -
        θ.totalCap (N + 1) (θ.inv.totalCoboundary (alternate Φ)) c := by
  set c' := restrictChain R W (N + 1) c
  set d' := restrictChain R W N ((EdgeTwist.trivial X R).boundary N c) with hd'
  simp only [totalCap_apply, map_sum]
  rw [Fin.sum_univ_castSucc (n := N + 1), Fin.sum_univ_succ (n := N + 1)
    (f := fun k ↦ inclDegree (N + 1 - (k : ℕ)) (θ.cap _ _ c'))]
  have hlast : ∀ x : TwistedChains W R (N + 1 - ((Fin.last (N + 1) : Fin (N + 2)) : ℕ)),
      θ.totalBoundary (inclDegree _ x) = 0 := by
    intro x
    have : ∀ (j : ℕ) (x : TwistedChains W R j), j = 0 → θ.totalBoundary (inclDegree j x) = 0 := by
      rintro j x rfl; exact θ.totalBoundary_inclDegree_zero x
    exact this _ x (by simp)
  have hzero : θ.cap (show ((0 : Fin (N + 2)) : ℕ) + (N + 1 - (0 : Fin (N + 2))) = N + 1 by simp)
      (fun σ ↦ θ.inv.totalCoboundary (alternate Φ) ⟨((0 : Fin (N + 2)) : ℕ), σ⟩) = 0 := by
    refine (congrArg (θ.cap _) (funext fun σ ↦ ?_)).trans (map_zero _)
    exact θ.inv.totalCoboundary_zero _ _
  rw [hlast, add_zero, hzero, LinearMap.zero_apply, map_zero, zero_add, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  obtain ⟨k, hk⟩ := k
  simp only [Fin.val_castSucc, Fin.val_succ]
  obtain ⟨m, rfl⟩ : ∃ m, N = k + m := ⟨N - k, by omega⟩
  have e1 : k + m + 1 - k = m + 1 := by omega
  have e2 : k + m + 1 - (k + 1) = m := by omega
  have e3 : k + m - k = m := by omega
  have cast : ∀ {K j j' n' : ℕ} (e : j = j') (φ : SingularSimplex W K → R) (h : K + j = n')
      (x : TwistedChains W R n'),
      inclDegree j (θ.cap h φ x) = inclDegree j' (θ.cap (e ▸ h) φ x) := by
    rintro K j _ n' rfl φ h x; rfl
  rw [cast e1, cast e2, cast e3, totalBoundary_inclDegree_succ,
    θ.boundary_cap_restrictChain (O := O) _ (fun σ h ↦ hΦ ⟨k, σ⟩ h) hc, map_smul, map_sub, smul_sub]
  congr 1
  · rw [← map_smul, ← LinearMap.smul_apply, ← map_smul]
    rfl
  · rw [← map_smul, ← LinearMap.smul_apply, ← map_smul, ← map_smul]
    congr 3
    funext σ
    rw [totalCoboundary_succ]
    rfl

end EdgeTwist

end Canon
