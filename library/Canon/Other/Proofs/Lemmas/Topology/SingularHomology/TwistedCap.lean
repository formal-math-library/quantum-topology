import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Twisted

/-!
# The cap product with twisted coefficients

The twisted coboundary of functions of simplices, and the Alexander–Whitney cap product of such
a cochain of the inverse twist with an untwisted chain, valued in twisted chains, together with
the formula for its boundary. Capping inside a subset leaves out the simplices that do not lie
in it.
-/

noncomputable section

open Finsupp

namespace Canon

/-- The positions of the front `k`-face in an `n`-simplex. -/
def frontIndex {k n : ℕ} (h : k ≤ n) : Fin (k + 1) → Fin (n + 1) :=
  Fin.castLE (Nat.succ_le_succ h)

/-- The positions of the back `m`-face in an `n`-simplex, from the vertex `k` on. -/
def backIndex {k m n : ℕ} (h : k + m = n) : Fin (m + 1) → Fin (n + 1) :=
  fun i ↦ ⟨k + i, by omega⟩

/-- The boundary formula of the cap product, on tuples. -/
lemma sum_front_smul_back {P R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {k m : ℕ}
    (ψ : (Fin (k + 1) → P) → R) (G : (Fin (m + 1) → P) → M) (v : Fin (k + m + 1 + 1) → P) :
    (∑ i : Fin (k + m + 1 + 1), (-1 : R) ^ (i : ℕ) •
        (ψ (v ∘ i.succAbove ∘ frontIndex (show k ≤ k + m by omega)) •
          G (v ∘ i.succAbove ∘ backIndex (k := k) rfl))) -
      ∑ j : Fin (k + 2), (-1 : R) ^ (j : ℕ) •
        (ψ (v ∘ frontIndex (show k + 1 ≤ k + m + 1 by omega) ∘ j.succAbove) •
          G (v ∘ backIndex (show k + 1 + m = k + m + 1 by omega))) =
    (-1 : R) ^ k • (ψ (v ∘ frontIndex (show k ≤ k + m + 1 by omega)) •
      ∑ l : Fin (m + 2), (-1 : R) ^ (l : ℕ) •
        G (v ∘ backIndex (show k + (m + 1) = k + m + 1 by omega) ∘ l.succAbove)) := by
  rw [← (finCongr (show k + 1 + (m + 1) = k + m + 1 + 1 by omega)).sum_comp, Fin.sum_univ_add,
    Fin.sum_univ_castSucc (n := k + 1), Fin.sum_univ_succ (n := m + 1)]
  have hlow : ∀ i : Fin (k + 1),
      (Fin.cast (show k + 1 + (m + 1) = k + m + 1 + 1 by omega)
          (Fin.castAdd (m + 1) i)).succAbove ∘ frontIndex (show k ≤ k + m by omega) =
        frontIndex (show k + 1 ≤ k + m + 1 by omega) ∘ i.castSucc.succAbove ∧
      (Fin.cast (show k + 1 + (m + 1) = k + m + 1 + 1 by omega)
          (Fin.castAdd (m + 1) i)).succAbove ∘ backIndex (k := k) rfl =
        backIndex (m := m) (show k + 1 + m = k + m + 1 by omega) := by
    intro i
    constructor <;> ext j <;>
      simp only [Fin.succAbove, frontIndex, backIndex, Function.comp_apply, Fin.lt_def,
        Fin.val_cast, Fin.val_castAdd, Fin.val_castSucc, Fin.val_castLE] <;> split_ifs <;>
      simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_castLE] at * <;> omega
  have hhigh : ∀ i : Fin (m + 1),
      (Fin.cast (show k + 1 + (m + 1) = k + m + 1 + 1 by omega)
          (Fin.natAdd (k + 1) i)).succAbove ∘ frontIndex (show k ≤ k + m by omega) =
        frontIndex (show k ≤ k + m + 1 by omega) ∧
      (Fin.cast (show k + 1 + (m + 1) = k + m + 1 + 1 by omega)
          (Fin.natAdd (k + 1) i)).succAbove ∘ backIndex (k := k) rfl =
        backIndex (show k + (m + 1) = k + m + 1 by omega) ∘ i.succ.succAbove := by
    intro i
    constructor <;> ext j <;>
      simp only [Fin.succAbove, frontIndex, backIndex, Function.comp_apply, Fin.lt_def,
        Fin.val_cast, Fin.val_natAdd, Fin.val_castSucc, Fin.val_succ,
          Fin.val_castLE] <;> split_ifs <;>
      simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_castLE] at * <;> omega
  have hfront : frontIndex (show k + 1 ≤ k + m + 1 by omega) ∘ (Fin.last (k + 1)).succAbove =
      frontIndex (show k ≤ k + m + 1 by omega) := by
    ext j; simp [frontIndex]
  have hback : backIndex (show k + (m + 1) = k + m + 1 by omega) ∘ (0 : Fin (m + 2)).succAbove =
      backIndex (m := m) (show k + 1 + m = k + m + 1 by omega) := by
    ext j; simp [backIndex]; omega
  simp only [finCongr_apply, (hlow _).1, (hlow _).2, (hhigh _).1, (hhigh _).2, hfront, hback,
    Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd, Fin.val_castSucc, Fin.val_last, Fin.val_zero,
    Fin.val_succ, pow_add, pow_one, pow_zero, one_smul, smul_add, Finset.smul_sum, smul_smul]
  rw [add_sub_add_left_eq_sub, sub_eq_add_neg, ← neg_smul, add_comm]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ ↦ ?_) <;> congr 1 <;> ring

namespace EdgeTwist

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R] {n k m : ℕ} (θ : EdgeTwist X R)

/-- The twisted coboundary of a function of simplices. -/
def coboundary (k : ℕ) : (SingularSimplex X k → R) →ₗ[R] (SingularSimplex X (k + 1) → R) where
  toFun φ σ := linearCombination R φ (θ.boundary k (single σ 1))
  map_add' φ ψ := funext fun σ ↦ by simp [linearCombination_apply, Finsupp.sum, mul_add,
    Finset.sum_add_distrib]
  map_smul' a φ := funext fun σ ↦ by
    simp [linearCombination_apply, Finsupp.sum, Finset.mul_sum, mul_left_comm]

/-- The coboundary on a simplex. -/
lemma coboundary_apply (φ : SingularSimplex X k → R) (σ : SingularSimplex X (k + 1)) :
    θ.coboundary k φ σ = ∑ i : Fin (k + 2),
      (-1 : R) ^ (i : ℕ) * (θ.height σ (simplexVertex (i.succAbove 0)) : Rˣ) * φ (σ.face i) := by
  simp [coboundary, boundary, map_sum]

/-- A cochain evaluated on a boundary is its coboundary evaluated on the chain. -/
lemma linearCombination_boundary (φ : SingularSimplex X k → R) (c : TwistedChains X R (k + 1)) :
    linearCombination R φ (θ.boundary k c) = linearCombination R (θ.coboundary k φ) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single σ a =>
    rw [← smul_single_one σ a, map_smul, map_smul, map_smul, linearCombination_single, one_smul]
    rfl

/-- The twisted coboundary squares to zero. -/
lemma coboundary_coboundary (φ : SingularSimplex X k → R) :
    θ.coboundary (k + 1) (θ.coboundary k φ) = 0 := by
  funext σ
  change linearCombination R (θ.coboundary k φ) (θ.boundary (k + 1) (single σ 1)) = 0
  rw [← linearCombination_boundary, boundary_boundary, map_zero]

/-- The height of the inverse twist. -/
lemma inv_height (σ : SingularSimplex X n) (p : ClosedSimplex n) :
    θ.inv.height σ p = (θ.height σ p)⁻¹ :=
  rfl

/-- The inverse of the trivial twist is the trivial twist. -/
@[simp]
lemma trivial_inv : (EdgeTwist.trivial X R).inv = EdgeTwist.trivial X R := by
  simp only [EdgeTwist.trivial, EdgeTwist.inv, inv_one]

/-- The coboundary of the trivial twist on a triangle. -/
lemma trivial_coboundary_one (φ : SingularSimplex X 1 → R) (σ : SingularSimplex X 2) :
    (EdgeTwist.trivial X R).coboundary 1 φ σ =
      φ (σ.face 0) - φ (σ.face 1) + φ (σ.face 2) := by
  have hone : ∀ p, (EdgeTwist.trivial X R).height σ p = 1 := fun _ ↦ rfl
  simp [coboundary_apply, hone, Fin.sum_univ_succ, sub_eq_add_neg, add_assoc]

/-- The cap product of a cochain with an untwisted chain. -/
def cap (h : k + m = n) :
    (SingularSimplex X k → R) →ₗ[R] TwistedChains X R n →ₗ[R] TwistedChains X R m where
  toFun φ := linearCombination R fun σ ↦
    φ (σ.comp (affineSimplex (simplexVertex ∘ frontIndex (show k ≤ n by omega)))) •
      θ.realize σ m (single (simplexVertex ∘ backIndex h) 1)
  map_add' φ ψ := lhom_ext fun σ a ↦ by simp [add_smul, smul_add]
  map_smul' a φ := lhom_ext fun σ b ↦ by simp [mul_assoc, mul_left_comm]

/-- The cap product with a simplex. -/
lemma cap_single (h : k + m = n) (φ : SingularSimplex X k → R) (σ : SingularSimplex X n) :
    θ.cap h φ (single σ 1) =
      φ (σ.comp (affineSimplex (simplexVertex ∘ frontIndex (show k ≤ n by omega)))) •
        θ.realize σ m (single (simplexVertex ∘ backIndex h) 1) := by
  simp [cap]

/-- The boundary of a cap product. -/
theorem boundary_cap (φ : SingularSimplex X k → R) (c : TwistedChains X R (k + m + 1)) :
    θ.boundary m (θ.cap (show k + (m + 1) = k + m + 1 by omega) φ c) =
      (-1 : R) ^ k • (θ.cap rfl φ ((EdgeTwist.trivial X R).boundary (k + m) c) -
        θ.cap (show k + 1 + m = k + m + 1 by omega) (θ.inv.coboundary k φ) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, smul_add, smul_sub]; abel
  | single σ a =>
    rw [← smul_single_one σ a]
    simp only [map_smul, ← smul_sub, smul_comm ((-1 : R) ^ k) a]
    congr 1
    set ψ : (Fin (k + 1) → ClosedSimplex (k + m + 1)) → R := fun u ↦
      ((θ.height σ (u 0))⁻¹ : Rˣ) * φ (σ.comp (affineSimplex u)) with hψ
    set G : (Fin (m + 1) → ClosedSimplex (k + m + 1)) → TwistedChains X R m := fun u ↦
      θ.realize σ m (single u 1) with hG
    have key := sum_front_smul_back (k := k) (m := m) ψ G simplexVertex
    have hlhs : θ.boundary m (θ.cap (show k + (m + 1) = k + m + 1 by omega) φ (single σ 1)) =
        ψ (simplexVertex ∘ frontIndex (show k ≤ k + m + 1 by omega)) •
          ∑ l : Fin (m + 2),
            (-1 : R) ^ (l : ℕ) • G ((simplexVertex : _ → ClosedSimplex (k + m + 1)) ∘
            backIndex (show k + (m + 1) = k + m + 1 by omega) ∘ l.succAbove) := by
      rw [cap_single, map_smul, ← realize_boundary]
      congr 1
      · simp [hψ, frontIndex]
      · simp only [affineBoundary, linearCombination_single, one_smul, map_sum, map_zsmul, hG,
          Function.comp_assoc]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [← Int.cast_smul_eq_zsmul R]; push_cast; rfl
    have hcapface : θ.cap rfl φ ((EdgeTwist.trivial X R).boundary (k + m) (single σ 1)) =
        ∑ i : Fin (k + m + 1 + 1), (-1 : R) ^ (i : ℕ) •
          (ψ ((simplexVertex : _ → ClosedSimplex (k + m + 1)) ∘
              i.succAbove ∘ frontIndex (show k ≤ k + m by omega)) •
            G (simplexVertex ∘ i.succAbove ∘ backIndex (k := k) rfl)) := by
      simp only [boundary, linearCombination_single, one_smul, map_sum, map_smul, cap_single]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hσ : σ.face i = σ.comp (affineSimplex (simplexVertex ∘ i.succAbove)) :=
        ContinuousMap.ext fun t ↦ congrArg σ (map_eq_affineSimplex _ t)
      have hmap : ∀ {l : ℕ} (f : Fin (l + 1) → Fin (k + m + 1)),
          mapAffine ((simplexVertex : _ → ClosedSimplex (k + m + 1)) ∘ i.succAbove) l
              (single (simplexVertex ∘ f) 1) = single (simplexVertex ∘ i.succAbove ∘ f) 1 := by
        intro l f
        rw [mapAffine_single]
        congr 1
        exact funext fun j ↦ affineSimplex_vertex _ _
      have htriv : ((EdgeTwist.trivial X R).height σ
          (simplexVertex (i.succAbove 0)) : R) = 1 := rfl
      rw [htriv, mul_one]
      congr 1
      rw [hG]
      dsimp only
      rw [← hmap, realize_mapAffine, hσ, smul_smul]
      congr 1
      have hcomp : (σ.comp (affineSimplex (simplexVertex ∘ i.succAbove))).comp
            (affineSimplex (simplexVertex ∘ frontIndex (show k ≤ k + m by omega))) =
          σ.comp (affineSimplex (simplexVertex ∘ i.succAbove ∘
            frontIndex (show k ≤ k + m by omega))) := by
        refine ContinuousMap.ext fun t ↦ congrArg σ ?_
        rw [affineSimplex_affineSimplex]
        congr 2
        exact funext fun j ↦ affineSimplex_vertex _ _
      rw [hψ, hcomp]
      simp only [Function.comp_apply]
      have h0 : frontIndex (show k ≤ k + m by omega) 0 = 0 := rfl
      rw [h0, mul_right_comm, Units.inv_mul, one_mul]
    have hcobd : θ.cap (show k + 1 + m = k + m + 1 by omega) (θ.inv.coboundary k φ) (single σ 1) =
        ∑ j : Fin (k + 2), (-1 : R) ^ (j : ℕ) •
          (ψ ((simplexVertex : _ → ClosedSimplex (k + m + 1)) ∘
              frontIndex (show k + 1 ≤ k + m + 1 by omega) ∘ j.succAbove) •
            G (simplexVertex ∘ backIndex (show k + 1 + m = k + m + 1 by omega))) := by
      rw [cap_single, coboundary_apply, Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_smul, hψ]
      dsimp only
      congr 1
      have hh := θ.height_affine σ
        (simplexVertex ∘ frontIndex (show k + 1 ≤ k + m + 1 by omega))
        (simplexVertex (j.succAbove 0))
      rw [affineSimplex_vertex] at hh
      have h0 : frontIndex (show k + 1 ≤ k + m + 1 by omega) 0 = 0 := rfl
      simp only [Function.comp_apply, h0, height_zero, one_mul] at hh
      rw [inv_height, hh, mul_assoc]
      congr 2
      refine congrArg φ (ContinuousMap.ext fun t ↦ congrArg σ ?_)
      show affineSimplex _ (stdSimplex.map j.succAbove t) = _
      rw [map_eq_affineSimplex, affineSimplex_affineSimplex]
      congr 2
      exact funext fun l ↦ affineSimplex_vertex _ _
    rw [hlhs, hcapface, hcobd, key, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

/-- A cap product vanishes when the cochain does on the front faces of the chain. -/
lemma cap_eq_zero (h : k + m = n) {φ : SingularSimplex X k → R} {A : Set X}
    (hφ : ∀ σ : SingularSimplex X k, Set.range σ ⊆ A → φ σ = 0) {c : TwistedChains X R n}
    (hc : c ∈ twistedWithin R A n) : θ.cap h φ c = 0 := by
  rw [← sum_single c, Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun σ hσ ↦ ?_
  rw [← smul_single_one σ, map_smul, cap_single,
    hφ _ ((Set.range_comp_subset_range _ σ).trans (hc hσ)), zero_smul, smul_zero]

/-- A cap product lies where the chain does. -/
lemma cap_mem_within (h : k + m = n) (φ : SingularSimplex X k → R) {A : Set X}
    {c : TwistedChains X R n} (hc : c ∈ twistedWithin R A n) :
    θ.cap h φ c ∈ twistedWithin R A m := by
  rw [← sum_single c, Finsupp.sum, map_sum]
  refine sum_mem fun σ hσ ↦ ?_
  rw [← smul_single_one σ, map_smul, cap_single]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (θ.realize_mem σ fun v _ ↦
    (Set.range_comp_subset_range _ σ).trans (hc hσ)))

variable {W : Set X}

/-- A simplex of a subset as one of the space. -/
def inclSimplex (W : Set X) (σ : SingularSimplex W n) : SingularSimplex X n :=
  (ContinuousMap.restrict W (ContinuousMap.id X)).comp σ

lemma inclSimplex_injective : Function.Injective (inclSimplex (n := n) W) := fun _ _ h ↦
  ContinuousMap.ext fun t ↦ Subtype.ext (DFunLike.congr_fun h t)

/-- The part of a chain made of the simplices lying in a subset, as chains of the subset. -/
def restrictChain (R : Type) [CommRing R] (W : Set X) (n : ℕ) :
    TwistedChains X R n →ₗ[R] TwistedChains W R n :=
  Finsupp.lcomapDomain (inclSimplex W) inclSimplex_injective

lemma restrictChain_incl (σ : SingularSimplex W n) (a : R) :
    restrictChain R W n (single (inclSimplex W σ) a) = single σ a := by
  ext τ
  classical
  simp [restrictChain, Finsupp.lcomapDomain, Finsupp.single_apply]

lemma restrictChain_single_of_not {σ : SingularSimplex X n} (h : ¬ Set.range σ ⊆ W) (a : R) :
    restrictChain R W n (single σ a) = 0 := by
  ext τ
  classical
  simp only [restrictChain, Finsupp.lcomapDomain, LinearMap.coe_mk, AddHom.coe_mk,
    Finsupp.comapDomain_apply, Finsupp.single_apply, Finsupp.coe_zero, Pi.zero_apply,
    ite_eq_right_iff]
  rintro rfl
  exact absurd (Set.range_subset_iff.2 fun t ↦ (τ t).2) h

/-- The boundary of the cap product inside a subset `W`, for a cochain that vanishes on the
simplices in `O` and a chain small with respect to `W` and `O`. -/
theorem boundary_cap_restrictChain (θ : EdgeTwist W R) {O : Set X}
    (φ : SingularSimplex W k → R)
    (hφ : ∀ σ : SingularSimplex W k, Set.range σ ⊆ Subtype.val ⁻¹' O → φ σ = 0)
    {c : TwistedChains X R (k + m + 1)}
    (hc : c ∈ twistedSmall R (fun b : Bool ↦ cond b W O) (k + m + 1)) :
    θ.boundary m
        (θ.cap (show k + (m + 1) = k + m + 1 by omega) φ (restrictChain R W (k + m + 1) c)) =
      (-1 : R) ^ k •
        (θ.cap rfl φ (restrictChain R W (k + m) ((EdgeTwist.trivial X R).boundary (k + m) c)) -
          θ.cap (show k + 1 + m = k + m + 1 by omega) (θ.inv.coboundary k φ)
            (restrictChain R W (k + m + 1) c)) := by
  rw [← sum_single c, Finsupp.sum]
  simp only [map_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  rw [← smul_single_one σ]
  simp only [map_smul, ← smul_sub, smul_comm ((-1 : R) ^ k) (c σ)]
  congr 1
  by_cases hW : Set.range σ ⊆ W
  · obtain ⟨τ, rfl⟩ : ∃ τ, inclSimplex W τ = σ :=
      ⟨⟨fun t ↦ ⟨σ t, hW ⟨t, rfl⟩⟩, σ.continuous.subtype_mk _⟩, ContinuousMap.ext fun _ ↦ rfl⟩
    rw [restrictChain_incl, θ.boundary_cap]
    simp only [boundary, linearCombination_single, one_smul, map_sum, map_smul]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show (inclSimplex W τ).face i = inclSimplex W (τ.face i) from rfl, restrictChain_incl]
    rfl
  · have hO : Set.range σ ⊆ O := by
      obtain ⟨(_ | _), hb⟩ := hc hσ
      · exact hb
      · exact absurd hb hW
    have hmem : restrictChain R W (k + m)
        ((EdgeTwist.trivial X R).boundary (k + m) (single σ 1)) ∈
          twistedWithin R (Subtype.val ⁻¹' O) (k + m) := by
      simp only [boundary, linearCombination_single, one_smul, map_sum, map_smul]
      refine sum_mem fun i _ ↦ Submodule.smul_mem _ _ ?_
      by_cases hi : Set.range (σ.face i) ⊆ W
      · obtain ⟨τ, hτ⟩ : ∃ τ, inclSimplex W τ = σ.face i :=
          ⟨⟨fun t ↦ ⟨σ.face i t, hi ⟨t, rfl⟩⟩, (σ.face i).continuous.subtype_mk _⟩,
            ContinuousMap.ext fun _ ↦ rfl⟩
        rw [← hτ, restrictChain_incl]
        refine single_mem_supported R 1 ?_
        rintro _ ⟨t, rfl⟩
        exact hO ((Set.range_comp_subset_range _ σ) ⟨t, (DFunLike.congr_fun hτ t).symm⟩)
      · rw [restrictChain_single_of_not hi]
        exact zero_mem _
    rw [restrictChain_single_of_not hW, θ.cap_eq_zero rfl hφ hmem]
    simp

end EdgeTwist

end Canon
