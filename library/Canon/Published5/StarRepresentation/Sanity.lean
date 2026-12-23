/-
Tests for the representations of a ∗-ring by unbounded operators.
-/
import Canon.Lemmas.Published5.ClosedDomain
import Canon.Published5.StarRepresentation
import Canon.Skein.Cluster.QuantumEnsemble.Schwartz

/-!
# Tests for the representations of a ∗-ring by unbounded operators

* Examples: all bounded operators on the whole space; multiplication operators on the square summable
  sequences, on the largest space on which all of them are defined.
* The domain is complete for the norms `x ↦ ‖ρ a x‖`, and it is everything when the operators are
  multiples of the identity.
* Unitary elements act by isometries, and the operators are determined on a dense subspace.
* The representations with a group action of the library, with the domain of the adjoints, are
  ∗-representations.
-/

noncomputable section

open Filter Topology
open scoped ENNReal InnerProductSpace

namespace Published5.StarRepresentationTests

section General

variable {A V : Type*} [Ring A] [StarRing A] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V] {D : Submodule ℂ V} {ρ : A →+* Module.End ℂ D}

/-- Property: the domain is complete for the norms `x ↦ ‖ρ a x‖`: where all the images of a sequence
converge, the sequence converges to an element of the domain, and so do the images. -/
theorem exists_tendsto (h : IsStarRepresentation D ρ) (u : ℕ → D)
    (hu : ∀ a, CauchySeq fun n => (ρ a (u n) : V)) :
    ∃ x : D, ∀ a, Tendsto (fun n => (ρ a (u n) : V)) atTop (𝓝 (ρ a x : V)) := by
  choose y hy using fun a => cauchySeq_tendsto_of_complete (hu a)
  have h1 : Tendsto (fun n => (u n : V)) atTop (𝓝 (y 1)) := by simpa using hy 1
  have hx : y 1 ∈ D := h.closure_domain_le ((Submodule.mem_iInf _).2 fun a =>
    mem_closure_domain_of_tendsto (isClosable_of_inner_apply h.dense (h.inner_apply a)) h1 (hy a))
  exact ⟨⟨y 1, hx⟩, fun a => by
    rw [apply_eq_of_tendsto h.dense (h.inner_apply a) (x := ⟨y 1, hx⟩) h1 (hy a)]
    exact hy a⟩

/-- Property: a representation by multiples of the identity is defined everywhere. -/
theorem eq_top_of_forall_smul (h : IsStarRepresentation D ρ) (hc : ∀ a, ∃ c : ℂ, ρ a = c • 1) :
    D = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨u, hu, hux⟩ := mem_closure_iff_seq_limit.1 (h.dense x)
  refine h.closure_domain_le ((Submodule.mem_iInf _).2 fun a => ?_)
  obtain ⟨c, hc⟩ := hc a
  exact mem_closure_domain_of_tendsto (isClosable_of_inner_apply h.dense (h.inner_apply a))
    (u := fun n => ⟨u n, hu n⟩) (y := c • x) hux (by simpa [hc] using hux.const_smul c)

/-- Property: the operators are determined by their values on a dense subspace. -/
theorem eq_of_forall_mem {ρ' : A →+* Module.End ℂ D} (h : IsStarRepresentation D ρ)
    (h' : IsStarRepresentation D ρ') {K : Set D} (hK : Dense ((↑) '' K : Set V))
    (heq : ∀ a, ∀ x ∈ K, ρ a x = ρ' a x) : ρ = ρ' := by
  refine RingHom.ext fun a => LinearMap.ext fun x => Subtype.ext ?_
  refine hK.eq_of_inner_left (𝕜 := ℂ) ?_
  rintro _ ⟨y, hy, rfl⟩
  rw [h.inner_apply, h'.inner_apply, heq _ y hy]

/-- Property: the domain is not zero, unless the whole space is. -/
theorem ne_bot [Nontrivial V] (h : IsStarRepresentation D ρ) : D ≠ ⊥ := by
  rintro rfl
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  have h1 : closure ({0} : Set V) = Set.univ := h.dense.closure_eq
  rw [closure_singleton] at h1
  exact hx (Set.mem_singleton_iff.1 (h1.symm.subset (Set.mem_univ x)))

/-- Property: unitary elements act by isometries. -/
theorem norm_apply_of_mem_unitary (h : IsStarRepresentation D ρ) {u : A} (hu : u ∈ unitary A)
    (x : D) : ‖(ρ u x : V)‖ = ‖(x : V)‖ := by
  have h1 : ⟪(ρ u x : V), ρ u x⟫_ℂ = ⟪(x : V), x⟫_ℂ := by
    rw [h.inner_apply, ← Module.End.mul_apply, ← map_mul, (Unitary.mem_iff.1 hu).1, map_one,
      Module.End.one_apply]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by exact_mod_cast h1)

/-- Non-example: a proper subspace is not the domain of a representation of the integers. -/
theorem not_isStarRepresentation_int (hD : D ≠ ⊤) (ρ : ℤ →+* Module.End ℂ D) :
    ¬ IsStarRepresentation D ρ := fun h =>
  hD (eq_top_of_forall_smul h fun n => ⟨n,
    ((eq_intCast ρ n).trans (zsmul_one n).symm).trans (Int.cast_smul_eq_zsmul ℂ n _).symm⟩)

variable (V) in
/-- Example: the bounded operators act on the whole space. -/
theorem isStarRepresentation_continuousLinearMap :
    IsStarRepresentation (A := V →L[ℂ] V) (⊤ : Submodule ℂ V)
      ((Submodule.topEquiv.symm.conjRingEquiv : Module.End ℂ V ≃+* _).toRingHom.comp
        ContinuousLinearMap.toLinearMapRingHom) where
  dense := dense_univ
  inner_apply a x y := (ContinuousLinearMap.adjoint_inner_right a (x : V) (y : V)).symm
  closure_domain_le := le_top

end General

/-- Link: the ∗-representations with a group action of the library, whose domain is that of the
adjoints of all the operators, are ∗-representations. -/
theorem isStarRepresentation_of_covariant {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]
    [StarModule ℂ A] {G : Type} [Group G] {act : G →* (A ≃⋆ₐ[ℂ] A)}
    (π : CovariantStarRepresentation A G act) :
    IsStarRepresentation π.S (π.rep : A →+* Module.End ℂ π.S) where
  dense := π.dense
  inner_apply := π.rep_star
  closure_domain_le x hx := by
    rw [← π.schwartzDomain_eq]
    refine (Submodule.mem_iInf _).2 fun a => ?_
    have h1 : LinearPMap.mk π.S (π.S.subtype ∘ₗ π.rep (star a)) ≤
        (π.S.schwartzOperator π.rep a).adjoint :=
      LinearPMap.IsFormalAdjoint.le_adjoint π.dense fun x y => π.rep_star a x y
    have h2 := LinearPMap.adjoint_isClosed (T := π.S.schwartzOperator π.rep a) π.dense
    have h3 : (π.S.schwartzOperator π.rep a).adjoint.closure =
        (π.S.schwartzOperator π.rep a).adjoint := LinearPMap.eq_of_eq_graph
      (h2.isClosable.graph_closure_eq_closure_graph.symm.trans h2.submodule_topologicalClosure_eq)
    have h4 := (h2.isClosable.closure_mono h1).1 ((Submodule.mem_iInf _).1 hx (star a))
    rwa [h3] at h4

section Multiplication

variable {A : Type*} [Ring A] [StarRing A] (h : A →+* (ℕ → ℂ))

/-- The square summable sequences `x` for which all the products `h a * x` are square summable. -/
def mulDomain : Submodule ℂ (lp (fun _ : ℕ => ℂ) 2) where
  carrier := {x | ∀ a, Memℓp (fun n => h a n * x n) 2}
  add_mem' {x y} hx hy a := by
    convert (hx a).add (hy a) using 1
    exact funext fun n => mul_add _ _ _
  zero_mem' a := by
    convert zero_memℓp using 1
    exact funext fun n => mul_zero _
  smul_mem' c x hx a := by
    convert (hx a).const_smul c using 1
    exact funext fun n => mul_left_comm _ _ _

/-- The multiplication of sequences by the functions `h a`. -/
def mulRep : A →+* Module.End ℂ (mulDomain h) where
  toFun a :=
    { toFun := fun x => ⟨⟨fun n => h a n * x.1 n, x.2 a⟩, fun b => by
        simpa [mul_assoc] using x.2 (b * a)⟩
      map_add' := fun x y => Subtype.ext (Subtype.ext (funext fun n => mul_add _ _ _))
      map_smul' := fun c x => Subtype.ext (Subtype.ext (funext fun n => mul_left_comm _ _ _)) }
  map_one' := LinearMap.ext fun x => Subtype.ext (Subtype.ext (funext fun n => by simp))
  map_mul' a b := LinearMap.ext fun x => Subtype.ext (Subtype.ext (funext fun n => by
    simp [mul_assoc]))
  map_zero' := LinearMap.ext fun x => Subtype.ext (Subtype.ext (funext fun n => by simp))
  map_add' a b := LinearMap.ext fun x => Subtype.ext (Subtype.ext (funext fun n =>
    (congrArg (· * x.1 n) (congrFun (map_add h a b) n)).trans (add_mul _ _ _)))

/-- Example: multiplication operators, on the space of all the sequences on which they are defined,
are a ∗-representation. -/
theorem isStarRepresentation_mulRep (hh : ∀ a, h (star a) = star (h a)) :
    IsStarRepresentation (mulDomain h) (mulRep h) := by
  have hD : Dense (mulDomain h : Set (lp (fun _ : ℕ => ℂ) 2)) := fun x => by
    refine mem_closure_of_tendsto (lp.hasSum_single (by simp) x) (.of_forall fun s =>
      Submodule.sum_mem _ fun i _ a => ?_)
    convert lp.memℓp (lp.single (E := fun _ : ℕ => ℂ) 2 i (h a i * x i)) using 1
    ext n
    rcases eq_or_ne n i with rfl | hn
    · simp
    · simp [hn]
  have hi : ∀ a (x y : mulDomain h),
      ⟪(mulRep h a x : lp (fun _ : ℕ => ℂ) 2), y⟫_ℂ = ⟪(x : lp (fun _ : ℕ => ℂ) 2),
        mulRep h (star a) y⟫_ℂ := fun a x y => by
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun n => ?_
    change ⟪h a n * x.1 n, y.1 n⟫_ℂ = ⟪x.1 n, h (star a) n * y.1 n⟫_ℂ
    rw [hh]
    simp [mul_assoc, mul_left_comm]
  refine ⟨hD, hi, fun x hx a => ?_⟩
  obtain ⟨y, hy⟩ := (mem_closure_domain_iff (isClosable_of_inner_apply hD (hi a))).1
    ((Submodule.mem_iInf _).1 hx a)
  have hc : ∀ n, Continuous fun z : lp (fun _ : ℕ => ℂ) 2 => z n := fun n =>
    (continuous_apply n).comp (lp.uniformContinuous_coe (E := fun _ : ℕ => ℂ)).continuous
  have key : (fun n => h a n * x n) = y := funext fun n => by
    have h1 : closure (Set.range fun z : mulDomain h => ((z : lp (fun _ : ℕ => ℂ) 2),
        (mulRep h a z : lp (fun _ : ℕ => ℂ) 2))) ⊆ {z | h a n * z.1 n = z.2 n} :=
      closure_minimal (by rintro _ ⟨z, rfl⟩; rfl) (isClosed_eq
        (continuous_const.mul ((hc n).comp continuous_fst)) ((hc n).comp continuous_snd))
    exact h1 hy
  rw [key]
  exact lp.memℓp y

/-- The domain of the multiplication operators of all sequences consists of the sequences with finite
support. -/
theorem mem_mulDomain_id_iff (x : lp (fun _ : ℕ => ℂ) 2) :
    x ∈ mulDomain (RingHom.id (ℕ → ℂ)) ↔ {n | x n ≠ 0}.Finite := by
  constructor
  · intro hx
    have h1 := ((hx fun n => (x n)⁻¹).summable (by simp)).tendsto_cofinite_zero
    refine (eventually_cofinite.1 (h1.eventually_lt_const one_pos)).subset fun n hn => ?_
    have hn' : x n ≠ 0 := hn
    simp [hn']
  · exact fun hx a => (memℓp_zero (hx.subset fun n hn => right_ne_zero_of_mul hn)).of_exponent_ge
      zero_le

/-- Example: all sequences act by multiplication on the sequences with finite support.  These are a
dense subspace, not the whole space, and the operators are not bounded. -/
theorem exists_isStarRepresentation_ne_top :
    ∃ (D : Submodule ℂ (lp (fun _ : ℕ => ℂ) 2)) (ρ : (ℕ → ℂ) →+* Module.End ℂ D),
      IsStarRepresentation D ρ ∧ (∀ x, x ∈ D ↔ {n | x n ≠ 0}.Finite) ∧ D ≠ ⊤ ∧
        ∀ a x n, (ρ a x : lp (fun _ : ℕ => ℂ) 2) n = a n * x.1 n := by
  exact ⟨_, mulRep (RingHom.id _), isStarRepresentation_mulRep _ fun _ => rfl,
    mem_mulDomain_id_iff, ne_top_of_forall_mem_iff mem_mulDomain_id_iff, fun _ _ _ => rfl⟩

end Multiplication

end Published5.StarRepresentationTests

end
