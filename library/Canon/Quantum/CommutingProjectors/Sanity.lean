import Canon.Lemmas.Quantum.GroundSpace
import Canon.Lemmas.Quantum.StringHamiltonian
import Canon.Lemmas.Quantum.StringSupport
import Canon.Quantum.CommutingProjectors
import Canon.Quantum.SiteOperator.Sanity
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Data.Finset.NoncommProd

/-!
# Tests for commuting local projectors and their local ground spaces

The projectors that forbid all but one state at each site form such a family, with the basis states
that are right on a set as the local ground space of that set. A family fails to be one when a
term is no projection, leaves its region or fails to commute, and two complementary projectors
are a family with no common zero vector. The projection onto a local ground space is the product
of the complementary projections, and a frustration-free family has its common kernel as the
ground space of the sum, with ground energy `0`. For every family the Hamiltonian is positive and
the common eigenvectors of the terms span the space, and the projection onto the local ground
space of a set acts only on that set.

The toric code on the edges of a periodic square lattice is a frustration-free family whose star
and plaquette terms are not diagonal in a common product basis. With squares of two by two sites
as regions, the terms inside a square are those whose corner lies in the square one smaller.
-/

namespace Quantum.CommutingProjectorsTest

variable {X : Type*} [Fintype X] [DecidableEq X] {L : X → Type*} [∀ x, Fintype (L x)]
  [∀ x, DecidableEq (L x)]

/-- The projection onto the configurations that differ from `z` at the site `x`. -/
noncomputable def siteTerm (z : ∀ x, L x) (x : X) :
    EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun y => if y x = z x then 0 else 1)

/-- The coordinates of a value of `siteTerm`. -/
theorem siteTerm_apply (z : ∀ x, L x) (x : X) (v : EuclideanSpace ℂ (∀ x, L x)) (y : ∀ x, L x) :
    (siteTerm z x v).ofLp y = if y x = z x then 0 else v.ofLp y := by
  simp [siteTerm, Matrix.mulVec_diagonal]

/-- A term acts only on its site. -/
theorem support_siteTerm_subset (z : ∀ x, L x) (x : X) :
    support (siteTerm z x) ⊆ (({x} : Finset X) : Set X) := by
  refine (SiteOperatorTest.support_subset_iff _ _).mpr
    ((SiteOperatorTest.exists_eq_localOpOn_iff _ _).mpr ⟨fun a b hab => ?_, ?_⟩)
  · have : a ≠ b := fun h => hab fun i _ => h ▸ rfl
    simp [siteTerm, Matrix.diagonal_apply_ne _ this]
  · intro a b a' b' ha hb hab hab'
    simp only [Finset.mem_singleton, forall_eq] at ha hb
    by_cases h : a x = b x
    · have e : a = b := funext fun i => if hi : i = x then hi ▸ h else hab i (by simpa using hi)
      have h' : a' x = b' x := by rw [← ha, ← hb, h]
      have e' : a' = b' := funext fun i =>
        if hi : i = x then hi ▸ h' else hab' i (by simpa using hi)
      simp [siteTerm, e, e', hb]
    · have n : a ≠ b := fun e => h (congrFun e x)
      have n' : a' ≠ b' := fun e => h (by rw [ha, hb, e])
      simp [siteTerm, Matrix.diagonal_apply_ne _ n, Matrix.diagonal_apply_ne _ n']

/-- The terms that forbid all but one state at each site are commuting local projectors, for any
regions that contain the sites. -/
theorem isCommutingLocalProjectors_siteTerm (z : ∀ x, L x) (R : X → Finset X)
    (hR : ∀ x, x ∈ R x) : IsCommutingLocalProjectors R (siteTerm z) := by
  refine ⟨fun x => ?_, fun x => ?_, fun x x' => ?_⟩
  · refine IsStarProjection.map ⟨?_, ?_⟩ _
    · rw [IsIdempotentElem, Matrix.diagonal_mul_diagonal]
      exact congrArg _ (funext fun y => by split_ifs <;> simp)
    · rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
      exact congrArg _ (funext fun y => by simp [apply_ite])
  · exact (support_siteTerm_subset z x).trans (by simpa using hR x)
  · rw [Commute, SemiconjBy, siteTerm, siteTerm, ← map_mul, ← map_mul,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    exact congrArg _ (congrArg _ (funext fun y => mul_comm _ _))

/-- The local ground space of `S` for these terms: the vectors whose configurations agree with `z`
at every site whose region lies in `S`. -/
theorem mem_localGroundSpace_siteTerm (z : ∀ x, L x) (R : X → Finset X) (S : Finset X)
    (v : EuclideanSpace ℂ (∀ x, L x)) :
    v ∈ localGroundSpace R (siteTerm z) S ↔
      ∀ y, v.ofLp y ≠ 0 → ∀ x, R x ⊆ S → y x = z x := by
  simp only [localGroundSpace, Submodule.mem_iInf, Set.mem_ofPred_eq, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, PiLp.ext_iff, siteTerm_apply, PiLp.zero_apply]
  constructor
  · intro h y hy x hx
    by_contra hne
    exact hy (by simpa [hne] using h x hx y)
  · intro h x hx y
    by_cases hy : v.ofLp y = 0
    · simp [hy]
    · simp [h y hy x hx]

/-- With one region at each site, the common kernel of all these terms is spanned by the basis
state `z`, which is not zero. -/
theorem localGroundSpace_siteTerm_univ (z : ∀ x, L x) (R : X → Finset X) :
    localGroundSpace R (siteTerm z) Finset.univ =
      Submodule.span ℂ {EuclideanSpace.single z (1 : ℂ)} := by
  ext v
  rw [mem_localGroundSpace_siteTerm, Submodule.mem_span_singleton]
  constructor
  · intro h
    refine ⟨v.ofLp z, PiLp.ext fun y => ?_⟩
    by_cases hy : y = z
    · simp [hy]
    · have : v.ofLp y = 0 :=
        not_not.mp fun hn => hy (funext fun x => h y hn x (Finset.subset_univ _))
      simp [hy, this]
  · rintro ⟨c, rfl⟩ y hy x -
    by_contra hne
    have : y ≠ z := fun e => hne (congrFun e x)
    simp [this] at hy

/-- Twice the identity is no projection, so it is no such family. -/
theorem not_isCommutingLocalProjectors_two :
    ¬ IsCommutingLocalProjectors (fun _ : Fin 1 => (Finset.univ : Finset (Fin 1)))
      (fun _ => (2 : ℂ) • (1 : EuclideanSpace ℂ (Fin 1 → Fin 2) →L[ℂ]
        EuclideanSpace ℂ (Fin 1 → Fin 2))) := fun h => by
  have := congrArg (fun T : EuclideanSpace ℂ (Fin 1 → Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 1 → Fin 2)
    => (T (EuclideanSpace.single 0 1)).ofLp 0) (h.isStarProjection 0).isIdempotentElem.eq
  norm_num at this

/-- A projection that reads the other site is not allowed in the region of one site. -/
theorem not_isCommutingLocalProjectors_region :
    ¬ IsCommutingLocalProjectors (fun _ : Fin 1 => ({1} : Finset (Fin 2)))
      (fun _ => Matrix.toEuclideanCLM (𝕜 := ℂ)
        (Matrix.diagonal fun y : Fin 2 → Fin 2 => if y 0 = 0 then (1 : ℂ) else 0)) := fun h => by
  obtain ⟨h0, -⟩ := (SiteOperatorTest.exists_eq_localOpOn_iff _ _).mp
    ((SiteOperatorTest.support_subset_iff _ _).mp (h.support_subset 0))
  obtain ⟨-, h1⟩ := (SiteOperatorTest.exists_eq_localOpOn_iff _ _).mp
    ((SiteOperatorTest.support_subset_iff _ _).mp (h.support_subset 0))
  have := h1 ![1, 0] ![1, 0] ![0, 0] ![0, 0] (by simp) (by simp) (by simp) (by simp)
  simp at this

/-- Two projectors onto states that are neither equal nor orthogonal do not commute. -/
theorem not_isCommutingLocalProjectors_noncommuting :
    ¬ IsCommutingLocalProjectors (fun _ : Fin 2 => (Finset.univ : Finset (Fin 1)))
      (fun i => Matrix.toEuclideanCLM (𝕜 := ℂ) (if i = 0
        then (Matrix.diagonal fun y : Fin 1 → Fin 2 => if y 0 = 0 then (1 : ℂ) else 0)
        else Matrix.of fun _ _ : Fin 1 → Fin 2 => (1 / 2 : ℂ))) := fun h => by
  have := congrArg (fun T => (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm T ![0] ![1]) (h.commute 0 1).eq
  simp [Matrix.diagonal_mul, Matrix.mul_diagonal] at this

/-- A set that contains no region has the whole space as its local ground space. -/
theorem localGroundSpace_outside
    (Q : Fin 1 → EuclideanSpace ℂ (Fin 2 → Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2 → Fin 2)) :
    localGroundSpace (fun _ => Finset.univ) Q {0} = ⊤ := by
  have : ¬ (Finset.univ : Finset (Fin 2)) ⊆ {0} := by decide
  simp [localGroundSpace, this]

/-- Complementary projectors commute but have no common zero vector: the family is frustrated. -/
theorem localGroundSpace_complement_eq_bot (z : ∀ x, L x) (x : X) :
    IsCommutingLocalProjectors (fun _ : Fin 2 => Finset.univ)
        (fun i => if i = 0 then siteTerm z x else 1 - siteTerm z x) ∧
      localGroundSpace (fun _ : Fin 2 => (Finset.univ : Finset X))
        (fun i => if i = 0 then siteTerm z x else 1 - siteTerm z x) Finset.univ = ⊥ := by
  have hp := (isCommutingLocalProjectors_siteTerm z (fun _ => Finset.univ)
    fun _ => Finset.mem_univ _).isStarProjection x
  refine ⟨⟨fun i => ?_, fun i => by simp, fun i j => ?_⟩, ?_⟩
  · fin_cases i
    · simpa using hp
    · simpa using hp.one_sub
  · fin_cases i <;> fin_cases j <;> simp [Commute, SemiconjBy, sub_mul, mul_sub]
  · refine (Submodule.eq_bot_iff _).mpr fun v hv => ?_
    simp only [localGroundSpace, Submodule.mem_iInf, Set.mem_ofPred_eq, Finset.subset_univ,
      forall_const, Fin.forall_fin_two, LinearMap.mem_ker] at hv
    obtain ⟨h0, h1⟩ := hv
    simp at h0 h1
    simpa [h0] using h1

variable {ι : Type*} {R : ι → Finset X}
  {Q : ι → EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x)}

/-- The product of the complementary projections of commuting projectors is a projection whose
fixed vectors are their common zero vectors. -/
theorem isStarProjection_noncommProd (h : IsCommutingLocalProjectors R Q) (s : Finset ι) :
    IsStarProjection (s.noncommProd (fun i => 1 - Q i) fun i _ j _ _ =>
        (Commute.one_left _).sub_left ((Commute.one_right _).sub_right (h.commute i j))) ∧
      ∀ v, s.noncommProd (fun i => 1 - Q i) (fun i _ j _ _ =>
          (Commute.one_left _).sub_left ((Commute.one_right _).sub_right (h.commute i j))) v = v ↔
        ∀ i ∈ s, Q i v = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨IsStarProjection.one _, fun v => iff_of_true rfl (by simp)⟩
  | insert a s ha ih =>
    erw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha]
    set p := s.noncommProd (fun i => 1 - Q i) _ with hp
    have hc : Commute (1 - Q a) p := Finset.noncommProd_commute _ _ _ _ fun i _ =>
      (Commute.one_left _).sub_left ((Commute.one_right _).sub_right (h.commute a i))
    refine ⟨(h.isStarProjection a).one_sub.mul ih.1 hc, fun v => ?_⟩
    simp only [Finset.forall_mem_insert, ← ih.2, mul_apply_eq_comp]
    constructor
    · intro hv
      have hQ : Q a ((1 - Q a) (p v)) = 0 := by
        have e : ∀ w, Q a (Q a w) = Q a w := fun w => congrArg
          (fun T : EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x) => T w)
          (h.isStarProjection a).isIdempotentElem.eq
        simp [e]
      rw [hv] at hQ
      refine ⟨hQ, ?_⟩
      have hv' : p ((1 - Q a) v) = v := by
        rw [← mul_apply_eq_comp, ← hc.eq, mul_apply_eq_comp, hv]
      simpa [hQ] using hv'
    · rintro ⟨hQ, hv⟩
      simp [hv, hQ]

/-- The projection onto the local ground space of `S` is the product, over the regions inside `S`,
of the complementary projections. -/
theorem starProjection_localGroundSpace [Fintype ι] (h : IsCommutingLocalProjectors R Q)
    (S : Finset X) :
    (localGroundSpace R Q S).starProjection =
      (Finset.univ.filter fun i => R i ⊆ S).noncommProd (fun i => 1 - Q i) fun i _ j _ _ =>
        (Commute.one_left _).sub_left ((Commute.one_right _).sub_right (h.commute i j)) := by
  obtain ⟨hp, hfix⟩ := isStarProjection_noncommProd h (Finset.univ.filter fun i => R i ⊆ S)
  set p := (Finset.univ.filter fun i => R i ⊆ S).noncommProd (fun i => 1 - Q i) _
  have key : localGroundSpace R Q S = p.range := by
    ext v
    have hr : v ∈ p.range ↔ p v = v := by
      refine ⟨?_, fun hv => ⟨v, hv⟩⟩
      rintro ⟨w, rfl⟩
      exact congrArg (fun T : EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x) =>
        T w) hp.isIdempotentElem.eq
    rw [hr, hfix]
    simp [localGroundSpace, LinearMap.mem_ker]
  obtain ⟨_, hU⟩ := isStarProjection_iff_eq_starProjection_range.mp hp
  simp only [key]
  exact hU.symm

/-- The kernel of the sum of the terms is their common kernel. -/
theorem ker_sum_eq [Fintype ι] (h : IsCommutingLocalProjectors R Q) :
    LinearMap.ker (∑ i, Q i).toLinearMap = localGroundSpace R Q Finset.univ := by
  ext v
  simp only [localGroundSpace, Submodule.mem_iInf, Set.mem_ofPred_eq, Finset.subset_univ,
    forall_const, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  refine ⟨fun hv i => ?_, fun hv => by simp [hv]⟩
  have key : ∀ j, RCLike.re (inner ℂ v (Q j v)) = ‖Q j v‖ ^ 2 := fun j => by
    have e : inner ℂ (Q j v) (Q j v) = inner ℂ v (Q j (Q j v)) :=
      (h.isStarProjection j).isSelfAdjoint.isSymmetric v (Q j v)
    rw [← mul_apply_eq_comp, (h.isStarProjection j).isIdempotentElem.eq] at e
    rw [← e, inner_self_eq_norm_sq]
  have hsum : ∑ j, ‖Q j v‖ ^ 2 = 0 := by
    simp only [← key, ← map_sum, ← inner_sum, ← sum_apply, hv]
    simp
  have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp hsum i (Finset.mem_univ i)
  simpa using this

/-- For a frustration-free family the ground space of the Hamiltonian is the common kernel. -/
theorem groundSpace_sum [Fintype ι] (h : IsCommutingLocalProjectors R Q)
    (hne : localGroundSpace R Q Finset.univ ≠ ⊥) :
    groundSpace (∑ i, Q i) = localGroundSpace R Q Finset.univ := by
  have hsa : IsSelfAdjoint (∑ i, Q i) :=
    isSelfAdjoint_sum (R := EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x)) _
      fun i _ => (h.isStarProjection i).isSelfAdjoint
  have hker := ker_sum_eq h
  rw [groundSpace_eq_of_isLeast _ hsa 0 ⟨?_, ?_⟩]
  · simpa [Module.End.eigenspace_def] using hker
  · simp only [Set.mem_ofPred_eq, Complex.ofReal_zero, Module.End.hasEigenvalue_iff,
      Module.End.eigenspace_def, zero_smul, sub_zero]
    rw [hker]
    exact hne
  · intro μ hμ
    obtain ⟨v, hv⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hμ
    have h1 : (∑ i, Q i) v = (μ : ℂ) • v := hv.apply_eq_smul
    have h2 : 0 ≤ RCLike.re (inner ℂ v ((∑ i, Q i) v)) := by
      rw [sum_apply, inner_sum, map_sum]
      refine Finset.sum_nonneg fun j _ => ?_
      have e : inner ℂ (Q j v) (Q j v) = inner ℂ v (Q j (Q j v)) :=
        (h.isStarProjection j).isSelfAdjoint.isSymmetric v (Q j v)
      rw [← mul_apply_eq_comp, (h.isStarProjection j).isIdempotentElem.eq] at e
      rw [← e]
      exact inner_self_nonneg
    rw [h1, inner_smul_right, inner_self_eq_norm_sq_to_K] at h2
    simp [← Complex.ofReal_pow] at h2
    exact nonneg_of_mul_nonneg_left h2 (by
      have := hv.2
      positivity)

section Properties

variable {ι : Type*} {R : ι → Finset X}
  {Q : ι → EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x)}

/-- The Hamiltonian of commuting projectors is positive. -/
theorem isPositive_sum [Fintype ι] (h : IsCommutingLocalProjectors R Q) : (∑ i, Q i).IsPositive :=
  ContinuousLinearMap.isPositive_sum _ fun i _ =>
    ContinuousLinearMap.IsPositive.of_isStarProjection (h.isStarProjection i)

/-- The terms are simultaneously diagonalisable: the vectors that each term either fixes or
annihilates span the whole space. -/
theorem span_commonEigenvectors_eq_top [Fintype ι] (h : IsCommutingLocalProjectors R Q) :
    Submodule.span ℂ {v | ∀ i, Q i v = 0 ∨ Q i v = v} = ⊤ := by
  classical
  suffices key : ∀ s : Finset ι, Submodule.span ℂ {v | ∀ i ∈ s, Q i v = 0 ∨ Q i v = v} = ⊤ by
    simpa using key Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    rw [eq_top_iff, ← ih, Submodule.span_le]
    intro v hv
    have idem : ∀ w, Q a (Q a w) = Q a w := fun w => congrArg
      (fun T : EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x) => T w)
      (h.isStarProjection a).isIdempotentElem.eq
    have comm : ∀ i, Q i (Q a v) = Q a (Q i v) := fun i => congrArg
      (fun T : EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x) => T v)
      (h.commute i a).eq
    rw [← add_sub_cancel (Q a v) v]
    refine add_mem (Submodule.subset_span ?_) (Submodule.subset_span ?_) <;> intro i hi <;>
      rcases Finset.mem_insert.mp hi with rfl | hi
    · exact .inr (idem v)
    · rcases hv i hi with e | e <;> simp [comm, e]
    · exact .inl (by simp [idem])
    · rcases hv i hi with e | e <;> simp [comm, e]

omit [∀ x, DecidableEq (L x)] in
/-- A common eigenvector has as its energy the number of terms that fix it. -/
theorem sum_apply_of_commonEigenvector [Fintype ι] [DecidableEq (EuclideanSpace ℂ (∀ x, L x))]
    {v : EuclideanSpace ℂ (∀ x, L x)} (hv : ∀ i, Q i v = 0 ∨ Q i v = v) :
    (∑ i, Q i) v = ((Finset.univ.filter fun i => Q i v = v).card : ℂ) • v := by
  have e : ∀ i, Q i v = if Q i v = v then v else 0 := fun i => by
    split_ifs with hi
    · exact hi
    · exact (hv i).resolve_right hi
  rw [sum_apply, Finset.sum_congr rfl fun i _ => e i, Finset.sum_ite, Finset.sum_const_zero,
    add_zero, Finset.sum_const, Nat.cast_smul_eq_nsmul]

/-- The projection onto the local ground space of `S` acts only on `S`. -/
theorem support_starProjection_localGroundSpace_subset [Fintype ι]
    (h : IsCommutingLocalProjectors R Q) (S : Finset X) :
    support (localGroundSpace R Q S).starProjection ⊆ (S : Set X) := by
  rw [starProjection_localGroundSpace h S]
  refine Finset.noncommProd_induction _ _ _ (fun T => support T ⊆ (S : Set X))
    (fun A B hA hB => (SiteOperatorTest.support_mul_subset A B).trans (Set.union_subset hA hB))
    (SiteOperatorTest.support_one.subset.trans (Set.empty_subset _)) fun i hi => ?_
  have e : (1 : EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x)) - Q i =
      1 + (-1 : ℂ) • Q i := by ext v; simp [sub_eq_add_neg]
  rw [e]
  refine (SiteOperatorTest.support_add_subset _ _).trans (Set.union_subset ?_ ?_)
  · exact SiteOperatorTest.support_one.subset.trans (Set.empty_subset _)
  · exact ((SiteOperatorTest.support_smul_subset _ _).trans (h.support_subset i)).trans
      (by exact_mod_cast (Finset.mem_filter.mp hi).2)

end Properties

section ToricCode

variable (n : ℕ) [NeZero n]

/-- The step along the axis `k` of the periodic square lattice of side `n`. -/
def step (k : Fin 2) : ZMod n × ZMod n :=
  if k = 0 then (1, 0) else (0, 1)

/-- The bit pattern of the star of the vertex `v` or of the plaquette with corner `p`, on the edges
`(w, k)` from `w` to `w + step k` of the lattice. -/
def toricPattern : (ZMod n × ZMod n) ⊕ (ZMod n × ZMod n) → (ZMod n × ZMod n) × Fin 2 → ZMod 2
  | .inl v => fun e => (if e.1 = v then 1 else 0) + if e.1 + step n e.2 = v then 1 else 0
  | .inr p => fun e => (if e.1 = p then 1 else 0) + if e.1 = p + step n (1 - e.2) then 1 else 0

/-- The four edges at a vertex, or around a plaquette. -/
def toricRegion :
    (ZMod n × ZMod n) ⊕ (ZMod n × ZMod n) → Finset ((ZMod n × ZMod n) × Fin 2)
  | .inl v => {(v, 0), (v, 1), (v - step n 0, 0), (v - step n 1, 1)}
  | .inr p => {(p, 0), (p, 1), (p + step n 1, 0), (p + step n 0, 1)}

/-- The terms `(1 - A_v) / 2` and `(1 - B_p) / 2` of the toric code. -/
noncomputable def toricTerm (i : (ZMod n × ZMod n) ⊕ (ZMod n × ZMod n)) :
    EuclideanSpace ℂ ((ZMod n × ZMod n) × Fin 2 → ZMod 2) →L[ℂ]
      EuclideanSpace ℂ ((ZMod n × ZMod n) × Fin 2 → ZMod 2) :=
  (2⁻¹ : ℂ) • (1 - match i with
    | .inl v => pauliXString (toricPattern n (.inl v))
    | .inr p => pauliZString (toricPattern n (.inr p)))

/-- Every star meets every plaquette in an even number of edges. -/
theorem plaquette_dotProduct_star (v p : ZMod n × ZMod n) :
    toricPattern n (.inr p) ⬝ᵥ toricPattern n (.inl v) = 0 := by
  have hs : ∀ w k, w + step n k = v ↔ w = v - step n k := fun w k => eq_sub_iff_add_eq.symm
  simp only [dotProduct, toricPattern, Fintype.sum_prod_type_right, Fin.sum_univ_two, mul_add,
    Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, hs, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  simp only [show (1 : Fin 2) - 0 = 1 from rfl, show (1 : Fin 2) - 1 = 0 from rfl]
  set f : ZMod n × ZMod n → ZMod 2 := fun w => if w = p then 1 else 0 with hf
  have e : ∀ w k, (if w = p + step n k then (1 : ZMod 2) else 0) = f (w - step n k) := fun w k => by
    simp only [hf, sub_eq_iff_eq_add]
  simp only [e]
  change f v + f v + (f (v - step n 1) + f (v - step n 0)) +
    (f (v - step n 0) + f (v - step n 1) +
      (f (v - step n 0 - step n 1) + f (v - step n 1 - step n 0))) = 0
  rw [sub_right_comm v (step n 1) (step n 0)]
  linear_combination (f v + f (v - step n 1) + f (v - step n 0) +
    f (v - step n 0 - step n 1)) * CharTwo.two_eq_zero (R := ZMod 2)

omit [NeZero n] in
/-- The pattern of a star or plaquette vanishes off its four edges. -/
theorem mem_toricRegion_of_ne_zero (i : (ZMod n × ZMod n) ⊕ (ZMod n × ZMod n))
    (e : (ZMod n × ZMod n) × Fin 2) (he : toricPattern n i e ≠ 0) : e ∈ toricRegion n i := by
  obtain ⟨w, k⟩ := e
  rcases i with v | p <;> fin_cases k <;>
    simp only [toricPattern, toricRegion, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
      Fin.zero_eta, Fin.mk_one] at he ⊢ <;>
    by_contra hne <;> simp_all [eq_sub_iff_add_eq]

/-- Half of one minus a self-adjoint involution is a projection. -/
theorem isStarProjection_half_one_sub {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [StarModule ℂ A] {a : A} (h1 : a * a = 1) (h2 : star a = a) :
    IsStarProjection ((2⁻¹ : ℂ) • (1 - a)) := by
  constructor
  · rw [IsIdempotentElem, smul_mul_smul_comm, mul_sub, sub_mul, sub_mul, one_mul, one_mul, mul_one,
      h1]
    rw [show (1 : A) - a - (a - 1) = (2 : ℂ) • (1 - a) by rw [two_smul]; abel, smul_smul]
    norm_num
  · rw [IsSelfAdjoint, star_smul, star_sub, star_one, h2]
    simp

/-- Multiples of the complements of commuting elements commute. -/
theorem commute_smul_one_sub {A : Type*} [Ring A] [Algebra ℂ A] (c : ℂ) {a b : A}
    (h : Commute a b) : Commute (c • (1 - a)) (c • (1 - b)) :=
  ((((Commute.one_left _).sub_left ((Commute.one_right _).sub_right h))).smul_right c).smul_left c

/-- The toric code is a family of commuting local projectors on the stars and plaquettes. -/
theorem isCommutingLocalProjectors_toricTerm :
    IsCommutingLocalProjectors (toricRegion n) (toricTerm n) := by
  have hc : ∀ v p : ZMod n × ZMod n,
      Commute (pauliXString (toricPattern n (.inl v))) (pauliZString (toricPattern n (.inr p))) :=
    fun v p => commute_pauliXString_pauliZString
      ((dotProduct_comm _ _).trans (plaquette_dotProduct_star n v p))
  refine ⟨fun i => ?_, fun i => ?_, fun i j => ?_⟩
  · rcases i with v | p
    · exact isStarProjection_half_one_sub (pauliXString_mul_self _) (star_pauliXString _)
    · exact isStarProjection_half_one_sub (pauliZString_mul_self _) (star_pauliZString _)
  · refine (SiteOperatorTest.support_smul_subset _ _).trans ?_
    rw [sub_eq_add_neg, ← neg_one_smul ℂ]
    refine (SiteOperatorTest.support_add_subset _ _).trans (Set.union_subset ?_ ?_)
    · exact SiteOperatorTest.support_one.subset.trans (Set.empty_subset _)
    refine (SiteOperatorTest.support_smul_subset _ _).trans ?_
    rcases i with v | p
    · exact (support_pauliXString_subset _).trans fun e => mem_toricRegion_of_ne_zero n _ e
    · exact (support_pauliZString_subset _).trans fun e => mem_toricRegion_of_ne_zero n _ e
  · refine commute_smul_one_sub _ ?_
    rcases i with v | p <;> rcases j with w | q
    · exact commute_pauliXString _ _
    · exact hc v q
    · exact (hc w p).symm
    · exact commute_pauliZString _ _

/-- The toric code is frustration-free. -/
theorem localGroundSpace_toricTerm_ne_bot :
    localGroundSpace (toricRegion n) (toricTerm n) Finset.univ ≠ ⊥ := by
  obtain ⟨ψ, h0, hX, hZ⟩ := exists_ne_zero_fixed_strings
    (fun v => toricPattern n (.inl v)) (fun p => toricPattern n (.inr p))
    fun v p => plaquette_dotProduct_star n v p
  refine (Submodule.ne_bot_iff _).mpr ⟨ψ, ?_, h0⟩
  simp only [localGroundSpace, Submodule.mem_iInf, LinearMap.mem_ker]
  rintro (v | p) - <;> simp [toricTerm, hX, hZ]

/-- On the lattice of side two the regions have four edges each, a star shares two edges with the
plaquette at the same corner, and the terms are not diagonal. -/
theorem toricTerm_two :
    (∀ i, (toricRegion 2 i).card = 4) ∧
      (toricRegion 2 (.inl 0) ∩ toricRegion 2 (.inr 0)).card = 2 ∧
      (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (toricTerm 2 (.inl 0))
        (toricPattern 2 (.inl 0)) 0 = -(2⁻¹ : ℂ) := by
  refine ⟨by decide, by decide, ?_⟩
  have hne : toricPattern 2 (.inl 0) ≠ 0 := fun h => absurd (congrFun h ((0, 0), 0)) (by decide)
  simp [toricTerm, pauliXString, hne]

end ToricCode

section Squares

variable {n : ℕ} [NeZero n]

/-- The square of side `ℓ` with corner `u` on the periodic square lattice of side `n`. -/
def square (u : ZMod n × ZMod n) (ℓ : ℕ) : Finset (ZMod n × ZMod n) :=
  Finset.univ.filter fun w => (w.1 - u.1).val < ℓ ∧ (w.2 - u.2).val < ℓ

/-- A square of two by two sites lies in a square of side less than the lattice exactly when its
corner lies in the square that is one smaller. -/
theorem square_two_subset_iff {ℓ : ℕ} (hℓ : ℓ < n) (u v : ZMod n × ZMod n) :
    square v 2 ⊆ square u ℓ ↔ v ∈ square u (ℓ - 1) := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hpos
  · simp only [square, Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => absurd (h (x := v) (by simp)) (by simp), fun h => by simp at h⟩
  have h1 : (1 : ZMod n).val = 1 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rfl
  have hsucc : ∀ a b : ZMod n, (a - b).val + 1 < n → (a + 1 - b).val = (a - b).val + 1 :=
    fun a b hab => by
    rw [show a + 1 - b = a - b + 1 by ring, ZMod.val_add_of_lt (by omega), h1]
  simp only [square, Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    have h00 := h (x := v) (by simp)
    have h11 := h (x := (v.1 + 1, v.2 + 1)) (by simp [h1])
    rw [hsucc _ _ (by omega), hsucc _ _ (by omega)] at h11
    omega
  · rintro ⟨hu₁, hu₂⟩ w ⟨hw₁, hw₂⟩
    have aux : ∀ a b c : ZMod n, (a - b).val < 2 → (b - c).val < ℓ - 1 → (a - c).val < ℓ := by
      intro a b c hab hbc
      rw [← sub_add_sub_cancel a b c, ZMod.val_add_of_lt (by omega)]
      omega
    exact ⟨aux _ _ _ hw₁ hu₁, aux _ _ _ hw₂ hu₂⟩

/-- For terms on the squares of two by two sites, the local ground space of a square is the
common kernel of the terms with corner in the square one smaller, and the projection onto it is
the product of their complementary projections. -/
theorem localGroundSpace_square {d : ℕ} {ℓ : ℕ} (hℓ : ℓ < n)
    {Q : ZMod n × ZMod n → EuclideanSpace ℂ (ZMod n × ZMod n → Fin d) →L[ℂ]
      EuclideanSpace ℂ (ZMod n × ZMod n → Fin d)}
    (h : IsCommutingLocalProjectors (square · 2) Q) (u : ZMod n × ZMod n) :
    localGroundSpace (square · 2) Q (square u ℓ) =
        ⨅ v ∈ square u (ℓ - 1), LinearMap.ker (Q v).toLinearMap ∧
      (localGroundSpace (square · 2) Q (square u ℓ)).starProjection =
        (square u (ℓ - 1)).noncommProd (fun v => 1 - Q v) fun i _ j _ _ =>
          (Commute.one_left _).sub_left ((Commute.one_right _).sub_right (h.commute i j)) := by
  refine ⟨?_, ?_⟩
  · simp only [localGroundSpace, Set.mem_ofPred_eq, square_two_subset_iff hℓ]
  · rw [starProjection_localGroundSpace h]
    refine Finset.noncommProd_congr ?_ (fun _ _ => rfl) _
    ext v
    simp [square_two_subset_iff hℓ]

/-- A single square of two by two sites sees exactly its own term. -/
theorem localGroundSpace_square_two {d : ℕ} (hn : 2 < n)
    {Q : ZMod n × ZMod n → EuclideanSpace ℂ (ZMod n × ZMod n → Fin d) →L[ℂ]
      EuclideanSpace ℂ (ZMod n × ZMod n → Fin d)}
    (h : IsCommutingLocalProjectors (square · 2) Q) (u : ZMod n × ZMod n) :
    localGroundSpace (square · 2) Q (square u 2) = LinearMap.ker (Q u).toLinearMap := by
  have : square u 1 = {u} := by
    ext w
    simp [square, ZMod.val_eq_zero, sub_eq_zero, Prod.ext_iff]
  rw [(localGroundSpace_square hn h u).1, this]
  simp

end Squares

end Quantum.CommutingProjectorsTest
