/-
Chains on a simplicial set with coefficients in a power of a local system of lines.
-/
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Simplicial sets with orientations

A local system of graded lines on a space that is given up to sign is recorded by its oriented
simplices: the simplices of the space with one of the two unit sections over them.  Reversal
exchanges the two sections.  The chains with coefficients in the `d`-th power of the local system
are the normalised chains on the oriented simplices, where reversal is the sign `(-1)^d`.

## Main definitions

* `StatementNotions.OpenModuli.OrientedSimplicialSet`: simplices with orientations and a degree.
* `StatementNotions.OpenModuli.OrientedSimplicialSet.Chains`: the chains with coefficients in the
  `d`-th power, in all degrees.
* `StatementNotions.OpenModuli.OrientedSimplicialSet.boundary`: their boundary map.
-/

open CategoryTheory Simplicial

universe u w

noncomputable section

namespace StatementNotions.OpenModuli

/-- A simplicial set with a local system of graded lines that is given up to sign, such as the
determinant lines of a family of surfaces: its simplices are recorded with an orientation of the
line over them, every one of them can be reversed, and it carries the degree of that line.

See more: costello-tcft-calabi-yau p.19
Convention: a pair `(X, E)` for lines with changes of sign as transition maps, which is what `det` is; simplices with one of the two unit sections stand for the space and the local system, and a sign that comes from a symmetry of the simplex makes the two equal. -/
structure OrientedSimplicialSet where
  /-- The oriented simplices. -/
  simplices : SSet.{u}
  /-- The same simplex with the opposite orientation. -/
  reverse : ∀ {n : ℕ}, simplices _⦋n⦌ → simplices _⦋n⦌
  /-- The degree of the line over a simplex. -/
  degree : ∀ {n : ℕ}, simplices _⦋n⦌ → ℤ
  reverse_reverse : ∀ {n : ℕ} (σ : simplices _⦋n⦌), reverse (reverse σ) = σ
  map_reverse : ∀ {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (σ : simplices _⦋n⦌),
    simplices.map θ.op (reverse σ) = reverse (simplices.map θ.op σ)
  degree_reverse : ∀ {n : ℕ} (σ : simplices _⦋n⦌), degree (reverse σ) = degree σ
  degree_map : ∀ {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (σ : simplices _⦋n⦌),
    degree (simplices.map θ.op σ) = degree σ

namespace OrientedSimplicialSet

variable (K : Type w) [CommRing K] (d : ℤ) (X : OrientedSimplicialSet.{u})

/-- Degenerate simplices are `0` and reversal is multiplication by `(-1)^d`. -/
def relations : Submodule K ((Σ n : ℕ, X.simplices _⦋n⦌) →₀ K) :=
  Submodule.span K ({x | ∃ (n : ℕ) (σ : X.simplices _⦋n⦌), x =
      Finsupp.single ⟨n, X.reverse σ⟩ 1 - ((d.negOnePow : ℤ) : K) • Finsupp.single ⟨n, σ⟩ 1} ∪
    {x | ∃ (n : ℕ) (σ : X.simplices _⦋n⦌), σ ∈ X.simplices.degenerate n ∧
      x = Finsupp.single ⟨n, σ⟩ 1})

/-- The chains with coefficients in the `d`-th power of the local system, in all degrees: a simplex
together with a section of that power over it, which is a multiple of the power of an orientation.
Degenerate simplices are zero.

See more: costello-tcft-calabi-yau p.20
Convention: normalised singular chains, for any commutative ring `K`; the source allows every functor of chains that computes homology with local coefficients; the boundary map is `OrientedSimplicialSet.boundary`. -/
abbrev Chains : Type (max u w) := ((Σ n : ℕ, X.simplices _⦋n⦌) →₀ K) ⧸ X.relations K d

variable {X}

/-- The chain of an oriented simplex. -/
def chain {n : ℕ} (σ : X.simplices _⦋n⦌) : X.Chains K d :=
  (X.relations K d).mkQ (Finsupp.single ⟨n, σ⟩ 1)

variable {K d}

theorem chain_reverse {n : ℕ} (σ : X.simplices _⦋n⦌) :
    chain K d (X.reverse σ) = ((d.negOnePow : ℤ) : K) • chain K d σ := by
  rw [chain, chain, ← map_smul, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (.inl ⟨n, σ, rfl⟩)

theorem chain_degenerate {n : ℕ} {σ : X.simplices _⦋n⦌} (h : σ ∈ X.simplices.degenerate n) :
    chain K d σ = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span (.inr ⟨n, σ, h, rfl⟩))

/-- A simplex reversed `k` times. -/
def turn (k : ℤ) {n : ℕ} (σ : X.simplices _⦋n⦌) : X.simplices _⦋n⦌ :=
  if Even k then σ else X.reverse σ

theorem chain_turn (k : ℤ) {n : ℕ} (σ : X.simplices _⦋n⦌) :
    chain K d (X.turn k σ) = (((d * k).negOnePow : ℤ) : K) • chain K d σ := by
  unfold turn
  split_ifs with h
  · rw [Int.negOnePow_even _ (h.mul_left d), Units.val_one, Int.cast_one, one_smul]
  · rw [chain_reverse, (Int.negOnePow_eq_iff d (d * k)).2 ?_]
    obtain ⟨m, rfl⟩ := Int.not_even_iff_odd.1 h
    exact ⟨-d * m, by ring⟩

section Lift

variable {M : Type*} [AddCommGroup M] [Module K M]

/-- Linear maps on chains that agree on the simplices are equal. -/
theorem chains_ext {f g : X.Chains K d →ₗ[K] M}
    (h : ∀ {n : ℕ} (σ : X.simplices _⦋n⦌), f (chain K d σ) = g (chain K d σ)) : f = g :=
  Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun ⟨_, σ⟩ => LinearMap.ext_ring (h σ))

/-- A function on simplices that reversal changes by `(-1)^d` and that vanishes on degenerate
simplices extends to the chains. -/
def lift (f : ∀ n : ℕ, X.simplices _⦋n⦌ → M)
    (hr : ∀ (n : ℕ) (σ : X.simplices _⦋n⦌), f n (X.reverse σ) = ((d.negOnePow : ℤ) : K) • f n σ)
    (h0 : ∀ (n : ℕ) (σ : X.simplices _⦋n⦌), σ ∈ X.simplices.degenerate n → f n σ = 0) :
    X.Chains K d →ₗ[K] M :=
  (X.relations K d).liftQ (Finsupp.linearCombination K fun σ => f σ.1 σ.2) <| by
    refine Submodule.span_le.2 ?_
    rintro x (⟨n, σ, rfl⟩ | ⟨n, σ, h, rfl⟩)
    · simp [hr]
    · simp [h0 n σ h]

theorem lift_chain (f : ∀ n : ℕ, X.simplices _⦋n⦌ → M) (hr h0) {n : ℕ}
    (σ : X.simplices _⦋n⦌) : lift (K := K) (d := d) f hr h0 (chain K d σ) = f n σ := by
  refine (Submodule.liftQ_apply _ _ _).trans ?_
  simp

end Lift

section Degrees

open scoped DirectSum

variable (K d X) in
/-- The chains of degree `m`: a simplex of dimension `n` with line in degree `e` has degree
`n + d e`. -/
def ofDegree (m : ℤ) : Submodule K (X.Chains K d) :=
  Submodule.span K {x | ∃ (n : ℕ) (σ : X.simplices _⦋n⦌), (n : ℤ) + d * X.degree σ = m ∧
    x = chain K d σ}

theorem chain_mem {n : ℕ} (σ : X.simplices _⦋n⦌) :
    chain K d σ ∈ X.ofDegree K d (n + d * X.degree σ) :=
  Submodule.subset_span ⟨n, σ, rfl, rfl⟩

/-- A linear map sends a homogeneous chain into a submodule if it does so for the simplices of its
degree. -/
theorem mem_of_mem_ofDegree {M : Type*} [AddCommGroup M] [Module K M] (F : X.Chains K d →ₗ[K] M)
    (S : Submodule K M) {m : ℤ}
    (h : ∀ (n : ℕ) (σ : X.simplices _⦋n⦌), (n : ℤ) + d * X.degree σ = m → F (chain K d σ) ∈ S)
    {x : X.Chains K d} (hx : x ∈ X.ofDegree K d m) : F x ∈ S := by
  refine (Submodule.span_le (p := S.comap F)).2 ?_ hx
  rintro _ ⟨n, σ, e, rfl⟩
  exact h n σ e

variable (K d X) in
/-- A chain as the sum of its homogeneous parts. -/
def decomposeChains : X.Chains K d →ₗ[K] ⨁ m : ℤ, X.ofDegree K d m :=
  lift (fun _ σ => DirectSum.lof K ℤ (fun m => X.ofDegree K d m) _ ⟨chain K d σ, chain_mem σ⟩)
    (fun n σ => by
      rw [← map_smul]
      refine DFinsupp.single_eq_of_sigma_eq (Sigma.ext ?_ ?_)
      · simp only [X.degree_reverse]
      · refine (Subtype.heq_iff_coe_eq fun x => ?_).2 (chain_reverse σ)
        simp only [X.degree_reverse])
    fun n σ h => by
      rw [show (⟨chain K d σ, chain_mem σ⟩ : X.ofDegree K d (n + d * X.degree σ)) = 0 from
        Subtype.ext (chain_degenerate h), map_zero]

/-- Every chain is uniquely a sum of homogeneous chains. -/
instance : DirectSum.Decomposition (X.ofDegree K d) :=
  DirectSum.Decomposition.ofLinearMap _ (decomposeChains K d X)
    (chains_ext fun σ => by
      rw [LinearMap.comp_apply, decomposeChains, lift_chain]
      exact DirectSum.coeLinearMap_lof _ _ _)
    (DirectSum.linearMap_ext K fun m => LinearMap.ext fun ⟨x, hx⟩ => by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, DirectSum.coeLinearMap_lof]
      induction hx using Submodule.span_induction with
      | mem x h =>
        obtain ⟨n, σ, rfl, rfl⟩ := h
        exact lift_chain _ _ _ σ
      | zero => exact (map_zero _).trans (map_zero _).symm
      | add x y hx hy h h' =>
        rw [map_add, h, h', ← map_add]
        rfl
      | smul c x hx h =>
        rw [map_smul, h, ← map_smul]
        rfl)

end Degrees

section Boundary

/-- The signed sum of the faces of a simplex. -/
def faceSum : ∀ n : ℕ, X.simplices _⦋n⦌ → X.Chains K d
  | 0, _ => 0
  | n + 1, σ => ∑ i : Fin (n + 2), (-1 : K) ^ (i : ℕ) • chain K d (X.simplices.δ i σ)

theorem faceSum_reverse (n : ℕ) (σ : X.simplices _⦋n⦌) :
    faceSum (K := K) (d := d) n (X.reverse σ) = ((d.negOnePow : ℤ) : K) • faceSum n σ := by
  cases n with
  | zero => exact (smul_zero _).symm
  | succ n =>
    rw [faceSum, faceSum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show X.simplices.δ i (X.reverse σ) = X.reverse (X.simplices.δ i σ) from
      X.map_reverse (SimplexCategory.δ i) σ, chain_reverse, smul_comm]

theorem faceSum_degenerate (n : ℕ) (σ : X.simplices _⦋n⦌) (h : σ ∈ X.simplices.degenerate n) :
    faceSum (K := K) (d := d) n σ = 0 := by
  cases n with
  | zero => rfl
  | succ m =>
    rw [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at h
    obtain ⟨j, τ, rfl⟩ := h
    have key : ∀ i : Fin (m + 2), i ≠ j.castSucc ∧ i ≠ j.succ →
        X.simplices.δ i (X.simplices.σ j τ) ∈ X.simplices.degenerate m := fun i hi => by
      by_contra hx
      have hmono := X.simplices.mono_of_nonDegenerate ⟨_, hx⟩
        (SimplexCategory.δ i ≫ SimplexCategory.σ j) τ
        (by rw [op_comp, Functor.map_comp_apply]; rfl)
      rw [SimplexCategory.mono_iff_injective] at hmono
      obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hi.1.symm
      obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq hi.2.symm
      have : a = b := hmono <| by
        show Fin.predAbove j (i.succAbove a) = Fin.predAbove j (i.succAbove b)
        rw [ha, hb, Fin.predAbove_castSucc_self, Fin.predAbove_succ_self]
      subst this
      exact Fin.castSucc_lt_succ.ne (ha.symm.trans hb)
    rw [faceSum, Finset.sum_eq_add j.castSucc j.succ Fin.castSucc_lt_succ.ne
      (fun i _ hi => by rw [chain_degenerate (key i hi), smul_zero]) (by simp) (by simp)]
    have h1 : X.simplices.δ j.castSucc (X.simplices.σ j τ) = τ :=
      congr($(X.simplices.δ_comp_σ_self (i := j)) τ)
    have h2 : X.simplices.δ j.succ (X.simplices.σ j τ) = τ :=
      congr($(X.simplices.δ_comp_σ_succ (i := j)) τ)
    rw [h1, h2, ← add_smul, Fin.val_castSucc, Fin.val_succ, pow_succ, mul_neg_one, add_neg_cancel,
      zero_smul]

variable (K d X) in
/-- The boundary map of the chains: the signed sum of the faces. -/
def boundary : X.Chains K d →ₗ[K] X.Chains K d := lift faceSum faceSum_reverse faceSum_degenerate

theorem boundary_chain {n : ℕ} (σ : X.simplices _⦋n⦌) :
    boundary K d X (chain K d σ) = faceSum n σ := lift_chain _ _ _ σ

end Boundary

/-- A map of oriented simplicial sets: it respects reversal and degrees. -/
structure Hom (X Y : OrientedSimplicialSet.{u}) where
  /-- The map of simplices. -/
  toFun : ∀ n : ℕ, X.simplices _⦋n⦌ → Y.simplices _⦋n⦌
  map_toFun : ∀ {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (σ : X.simplices _⦋n⦌),
    Y.simplices.map θ.op (toFun n σ) = toFun m (X.simplices.map θ.op σ)
  reverse_toFun : ∀ (n : ℕ) (σ : X.simplices _⦋n⦌), Y.reverse (toFun n σ) = toFun n (X.reverse σ)
  degree_toFun : ∀ (n : ℕ) (σ : X.simplices _⦋n⦌), Y.degree (toFun n σ) = X.degree σ

/-- The identity. -/
def Hom.refl (X : OrientedSimplicialSet.{u}) : X.Hom X where
  toFun _ σ := σ
  map_toFun _ _ := rfl
  reverse_toFun _ _ := rfl
  degree_toFun _ _ := rfl

section Map

variable {Y : OrientedSimplicialSet.{u}}

theorem Hom.toFun_mem_degenerate (φ : X.Hom Y) {n : ℕ} {σ : X.simplices _⦋n⦌}
    (h : σ ∈ X.simplices.degenerate n) : φ.toFun n σ ∈ Y.simplices.degenerate n := by
  obtain ⟨m, hm, θ, τ, rfl⟩ := h
  exact ⟨m, hm, θ, φ.toFun m τ, φ.map_toFun θ τ⟩

variable (K d) in
/-- The map of chains induced by a map of oriented simplicial sets. -/
def Hom.mapChains (φ : X.Hom Y) : X.Chains K d →ₗ[K] Y.Chains K d :=
  lift (fun n σ => chain K d (φ.toFun n σ)) (fun n σ => by rw [← φ.reverse_toFun, chain_reverse])
    fun _ _ h => chain_degenerate (φ.toFun_mem_degenerate h)

theorem Hom.mapChains_chain (φ : X.Hom Y) {n : ℕ} (σ : X.simplices _⦋n⦌) :
    φ.mapChains K d (chain K d σ) = chain K d (φ.toFun n σ) := lift_chain _ _ _ σ

theorem Hom.mapChains_refl (x : X.Chains K d) : (Hom.refl X).mapChains K d x = x :=
  LinearMap.congr_fun (f := (Hom.refl X).mapChains K d) (g := LinearMap.id)
    (chains_ext fun σ => (Hom.refl X).mapChains_chain σ) x

theorem Hom.mapChains_mem (φ : X.Hom Y) {m : ℤ} {x : X.Chains K d} (hx : x ∈ X.ofDegree K d m) :
    φ.mapChains K d x ∈ Y.ofDegree K d m :=
  mem_of_mem_ofDegree _ _ (fun n σ e => by
    rw [φ.mapChains_chain, ← e, ← φ.degree_toFun]
    exact chain_mem _) hx

theorem Hom.boundary_mapChains (φ : X.Hom Y) (x : X.Chains K d) :
    boundary K d Y (φ.mapChains K d x) = φ.mapChains K d (boundary K d X x) := by
  refine LinearMap.congr_fun (f := boundary K d Y ∘ₗ φ.mapChains K d)
    (g := φ.mapChains K d ∘ₗ boundary K d X) (chains_ext fun {n} σ => ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, φ.mapChains_chain, boundary_chain,
    boundary_chain]
  cases n with
  | zero => exact (map_zero _).symm
  | succ n =>
    rw [faceSum, faceSum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, φ.mapChains_chain]
    exact congrArg _ (congrArg _ (φ.map_toFun (SimplexCategory.δ i) σ))

end Map

end OrientedSimplicialSet

end StatementNotions.OpenModuli

end
