import Canon.Other.Proofs.Lemmas.QuantumGroup.Exchange.Action
import Canon.Other.Proofs.Lemmas.QuantumGroup.TypeOne.HighestWeight

/-!
# Weight representations of a root datum over a field

Forgetting the weights down to their values on the simple coroots turns a weight representation of
any root datum over a field into one of the weight lattice, hence into a module of the quantum
group of type 1. In finite type, off roots of unity, this gives every subrepresentation a
complement that is again a subrepresentation.

## Main definitions

* `Canon.WeightRepresentation.corootValues`: the values of a weight on the simple coroots.
* `Canon.WeightRepresentation.toWeightLattice`: the representation of the weight lattice.
* `Canon.WeightRepresentation.Subrepresentation`: a graded subspace stable under the operators.

## Main results

* `Canon.WeightRepresentation.Subrepresentation.exists_retraction`: complete reducibility.
-/

noncomputable section

namespace Canon

universe u v w

variable {I : Type w} {D : CartanDatum I} {X : Type v} [AddCommGroup X] {R : RootDatum D X}
  {S : Type u} [CommRing S] {q : Sˣ}

namespace WeightRepresentation

variable (R) in
/-- The values of a weight on the simple coroots. -/
def corootValues : X →ₗ[ℤ] I → ℤ := LinearMap.pi R.coroot

@[simp]
theorem corootValues_apply (μ : X) (i : I) : corootValues R μ i = R.coroot i μ := rfl

theorem corootValues_root (j : I) : corootValues R (R.root j) = D.weightLattice.root j :=
  funext fun i => R.coroot_root i j

theorem corootValues_rootHom (η : I →₀ ℤ) :
    corootValues R (R.rootHom η) = D.weightLattice.rootHom η := by
  induction η using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single i n => rw [R.rootHom_single, D.weightLattice.rootHom_single, map_smul, corootValues_root]

variable (V : WeightRepresentation R q)

/-- The sum of the weight spaces of the weights with given values on the coroots. -/
def corootSpace (l : I → ℤ) : Submodule S V.space :=
  ⨆ (μ) (_ : corootValues R μ = l), V.weightSpace μ

theorem weightSpace_le_corootSpace (μ : X) : V.weightSpace μ ≤ V.corootSpace (corootValues R μ) :=
  le_iSup₂_of_le μ rfl le_rfl

/-- A map sending each weight space into a subspace sends the sum of those of one coroot value
there. -/
theorem mem_of_mem_corootSpace {M : Type*} [AddCommGroup M] [Module S M] {N : Submodule S M}
    (f : V.space →ₗ[S] M) {l : I → ℤ}
    (h : ∀ μ, corootValues R μ = l → ∀ v ∈ V.weightSpace μ, f v ∈ N) {v : V.space}
    (hv : v ∈ V.corootSpace l) : f v ∈ N :=
  (iSup₂_le fun μ hμ x hx => h μ hμ x hx : V.corootSpace l ≤ N.comap f) hv

theorem iSupIndep_corootSpace : iSupIndep V.corootSpace := by
  classical
  refine iSupIndep_def.2 fun l => Submodule.disjoint_def.2 fun x hx hx' => ?_
  set P := V.weightScalar fun μ => if corootValues R μ = l then 1 else 0
  have h₁ : (P - 1) x = 0 := (Submodule.mem_bot S).1
    (V.mem_of_mem_corootSpace (N := ⊥) (P - 1) (fun μ hμ v hv => by
      simp [P, V.weightScalar_apply _ hv, hμ]) hx)
  have h₀ : P x = 0 := (iSup₂_le fun m hm v hv => (Submodule.mem_bot S).1
    (V.mem_of_mem_corootSpace (N := ⊥) P (fun μ hμ w hw => by
      simp [P, V.weightScalar_apply _ hw, hμ, hm]) hv) :
      ⨆ (m) (_ : m ≠ l), V.corootSpace m ≤ LinearMap.ker P) hx'
  simpa [h₀] using h₁

/-- The weight representation of the weight lattice with the same operators. -/
@[reducible]
def toWeightLattice : WeightRepresentation D.weightLattice q where
  space := V.space
  weightSpace := V.corootSpace
  weightSpace_indep := V.iSupIndep_corootSpace
  iSup_weightSpace := top_le_iff.1 <| V.iSup_weightSpace.ge.trans <| iSup_le fun μ =>
    le_iSup_of_le (corootValues R μ) (V.weightSpace_le_corootSpace μ)
  E := V.E
  F := V.F
  E_mem i l v hv := V.mem_of_mem_corootSpace
    (N := V.corootSpace (l + D.weightLattice.root i)) (V.E i) (fun μ hμ x hx => by
    rw [← hμ, ← corootValues_root (R := R), ← map_add]
    exact V.weightSpace_le_corootSpace _ (V.E_mem i μ x hx)) hv
  F_mem i l v hv := V.mem_of_mem_corootSpace
    (N := V.corootSpace (l - D.weightLattice.root i)) (V.F i) (fun μ hμ x hx => by
    rw [← hμ, ← corootValues_root (R := R), ← map_sub]
    exact V.weightSpace_le_corootSpace _ (V.F_mem i μ x hx)) hv
  E_F_self i l v hv := by
    have := V.mem_of_mem_corootSpace (N := ⊥)
      (V.E i * V.F i - V.F i * V.E i -
        qInt (q ^ D.d i) (D.weightLattice.coroot i l) • (1 : Module.End S V.space))
      (fun μ hμ x hx => by
        subst hμ
        rw [Submodule.mem_bot]
        simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
          Module.End.one_apply, V.E_F_self i μ x hx]
        exact sub_self _) hv
    simpa [sub_eq_zero] using this
  E_F_ne := V.E_F_ne
  serre_E := V.serre_E
  serre_F := V.serre_F

theorem weightProj_mul_E (i : I) (μ : X) :
    V.weightProj (μ + R.root i) * V.E i = V.E i * V.weightProj μ :=
  V.ext_weight fun ν v hv => by
    rcases eq_or_ne ν μ with rfl | h
    · simp [V.weightProj_self hv, V.weightProj_self (V.E_mem i ν v hv)]
    · simp [V.weightProj_ne h hv, V.weightProj_ne (μ := μ + R.root i)
        (fun e => h (add_right_cancel e)) (V.E_mem i ν v hv)]

theorem weightProj_mul_F (i : I) (μ : X) :
    V.weightProj (μ - R.root i) * V.F i = V.F i * V.weightProj μ :=
  V.ext_weight fun ν v hv => by
    rcases eq_or_ne ν μ with rfl | h
    · simp [V.weightProj_self hv, V.weightProj_self (V.F_mem i ν v hv)]
    · simp [V.weightProj_ne h hv, V.weightProj_ne (μ := μ - R.root i)
        (fun e => h (sub_left_injective e)) (V.F_mem i ν v hv)]

/-- A subrepresentation: a subspace with the weight components of each of its vectors, stable
under every `E i` and `F i`. -/
structure Subrepresentation where
  /-- The subspace. -/
  toSubmodule : Submodule S V.space
  weightProj_mem' : ∀ μ, ∀ v ∈ toSubmodule, V.weightProj μ v ∈ toSubmodule
  E_mem' : ∀ i, ∀ v ∈ toSubmodule, V.E i v ∈ toSubmodule
  F_mem' : ∀ i, ∀ v ∈ toSubmodule, V.F i v ∈ toSubmodule

section Field

variable {K : Type u} [Field K] {r : Kˣ} {W : WeightRepresentation R r}

open QuantumGroup in
/-- The operators of the quantum group preserve a subspace that the generators preserve. -/
theorem actionHom_mem (hq : ∀ n : ℕ, 0 < n → r ^ n ≠ 1)
    (U : Submodule K W.toWeightLattice.space)
    (hE : ∀ i, ∀ v ∈ U, W.E i v ∈ U) (hF : ∀ i, ∀ v ∈ U, W.F i v ∈ U)
    (hK : ∀ γ, ∀ v ∈ U, W.toWeightLattice.KOp γ v ∈ U) (u : QuantumGroup D.rootLattice r)
    {v : W.space} (hv : v ∈ U) : W.toWeightLattice.actionHom hq u v ∈ U := by
  have hu : u ∈ Algebra.adjoin K (Set.range (QuantumGroup.E (R := D.rootLattice) (q := r)) ∪
    Set.range QuantumGroup.F ∪
      Set.range QuantumGroup.K) := by rw [adjoin_generators]; trivial
  induction hu using Algebra.adjoin_induction generalizing v with
  | mem x hx =>
    rcases hx with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨γ, rfl⟩
    · rw [actionHom_E]; exact hE i v hv
    · rw [actionHom_F]; exact hF i v hv
    · rw [actionHom_K]; exact hK γ v hv
  | algebraMap c => rw [AlgHom.commutes]; exact Submodule.smul_mem _ c hv
  | mul a b _ _ ha hb => rw [map_mul]; exact ha (hb hv)
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ (ha hv) (hb hv)

namespace Subrepresentation

/-- The scalar operators on weights preserve a subrepresentation. -/
theorem weightScalar_mem (U : W.Subrepresentation) (c : X → K) {v : W.space}
    (hv : v ∈ U.toSubmodule) : W.weightScalar c v ∈ U.toSubmodule := by
  classical
  obtain ⟨s, hs⟩ := W.exists_weights
  have h := LinearMap.congr_fun (W.sum_weightProj hs) v
  simp only [LinearMap.sum_apply, Module.End.one_apply] at h
  rw [← h, map_sum]
  exact Submodule.sum_mem _ fun μ _ => by
    rw [W.weightScalar_apply c (W.weightProj_mem μ v)]
    exact Submodule.smul_mem _ _ (U.weightProj_mem' μ v hv)

/-- A projection on a subrepresentation that commutes with the operators gives a retraction that
keeps the weights. -/
theorem exists_retraction_of_projection (U : W.Subrepresentation) (p' : W.space →ₗ[K] W.space)
    (pmem : ∀ v, p' v ∈ U.toSubmodule) (pid : ∀ v ∈ U.toSubmodule, p' v = v)
    (pE : ∀ i v, p' (W.E i v) = W.E i (p' v)) (pF : ∀ i v, p' (W.F i v) = W.F i (p' v)) :
    ∃ e : W ⟶ W, (∀ v, e.toLinearMap v ∈ U.toSubmodule) ∧
      ∀ v ∈ U.toSubmodule, e.toLinearMap v = v := by
  let e : W.space →ₗ[K] W.space :=
    W.weightLift fun μ => W.weightProj μ ∘ₗ p' ∘ₗ (W.weightSpace μ).subtype
  have he : ∀ μ, ∀ v ∈ W.weightSpace μ, e v = W.weightProj μ (p' v) := fun μ v hv =>
    W.weightLift_apply _ hv
  refine ⟨⟨e, fun μ v hv => he μ v hv ▸ W.weightProj_mem μ _, fun i v => ?_, fun i v => ?_⟩,
    fun v => ?_, fun v hv => ?_⟩
  · refine LinearMap.congr_fun (W.ext_weight (f := e ∘ₗ W.E i) (g := W.E i ∘ₗ e)
      fun μ x hx => ?_) v
    rw [LinearMap.comp_apply, LinearMap.comp_apply, he _ _ (W.E_mem i μ x hx), he _ _ hx, pE]
    exact LinearMap.congr_fun (W.weightProj_mul_E i μ) _
  · refine LinearMap.congr_fun (W.ext_weight (f := e ∘ₗ W.F i) (g := W.F i ∘ₗ e)
      fun μ x hx => ?_) v
    rw [LinearMap.comp_apply, LinearMap.comp_apply, he _ _ (W.F_mem i μ x hx), he _ _ hx, pF]
    exact LinearMap.congr_fun (W.weightProj_mul_F i μ) _
  · exact (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.congr_fun
      (W.ext_weight (f := U.toSubmodule.mkQ ∘ₗ e) (g := 0) fun μ x hx =>
        (Submodule.Quotient.mk_eq_zero _).2
          (he μ x hx ▸ U.weightProj_mem' μ _ (pmem x))) v)
  · classical
    obtain ⟨s, hs⟩ := W.exists_weights
    have h := LinearMap.congr_fun (W.sum_weightProj hs) v
    simp only [LinearMap.sum_apply, Module.End.one_apply] at h
    change e v = v
    conv_lhs => rw [← h]
    conv_rhs => rw [← h]
    rw [map_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [he μ _ (W.weightProj_mem μ v), pid _ (U.weightProj_mem' μ v hv),
      W.weightProj_self (W.weightProj_mem μ v)]

/-- Complete reducibility: in finite type and off roots of unity, a subrepresentation is the
image of an idempotent endomorphism. -/
theorem exists_retraction (hD : D.IsFiniteType) (hq : ∀ n : ℕ, 0 < n → r ^ n ≠ 1)
    (U : W.Subrepresentation) : ∃ e : W ⟶ W, (∀ v, e.toLinearMap v ∈ U.toSubmodule) ∧
      ∀ v ∈ U.toSubmodule, e.toLinearMap v = v := by
  let := W.toWeightLattice.toModule hq
  have := W.toWeightLattice.isScalarTower hq
  have : FiniteDimensional K W.toWeightLattice.space := W.finite
  have hss := QuantumGroup.isSemisimpleModule_of_isTypeOne hD hq (W.toWeightLattice.isTypeOne hq)
  have hK : ∀ γ, ∀ v ∈ U.toSubmodule, W.toWeightLattice.KOp γ v ∈ U.toSubmodule := fun γ v hv => by
    convert U.weightScalar_mem
      (fun μ => ((r ^ D.weightPairing (corootValues R μ) γ : Kˣ) : K)) hv using 1
    refine LinearMap.congr_fun (W.ext_weight fun μ x hx => ?_) v
    rw [W.weightScalar_apply _ hx,
      W.toWeightLattice.KOp_apply γ (W.weightSpace_le_corootSpace μ hx)]
  let N : Submodule (QuantumGroup D.rootLattice r) W.toWeightLattice.space :=
    { carrier := U.toSubmodule
      add_mem' := U.toSubmodule.add_mem
      zero_mem' := U.toSubmodule.zero_mem
      smul_mem' := fun u v hv => actionHom_mem hq U.toSubmodule U.E_mem' U.F_mem' hK u hv }
  obtain ⟨C, hC⟩ := exists_isCompl N
  let p : W.toWeightLattice.space →ₗ[QuantumGroup D.rootLattice r] W.toWeightLattice.space :=
    N.subtype ∘ₗ Submodule.projectionOnto N C hC
  have pK : ∀ (c : K) v, p (c • v) = c • p v := fun c v => p.map_smul_of_tower c v
  let p' : W.space →ₗ[K] W.space :=
    { toFun := p, map_add' := p.map_add, map_smul' := pK }
  have pmem : ∀ v, p' v ∈ U.toSubmodule := fun v => (Submodule.projectionOnto N C hC v).2
  have pid : ∀ v ∈ U.toSubmodule, p' v = v := fun v hv =>
    congrArg Subtype.val (Submodule.projectionOnto_apply_left hC ⟨v, hv⟩)
  have pE : ∀ i v, p' (W.E i v) = W.E i (p' v) := fun i v => by
    have h := p.map_smul (QuantumGroup.E i) v
    change p (W.toWeightLattice.actionHom hq (QuantumGroup.E i) v) =
      W.toWeightLattice.actionHom hq (QuantumGroup.E i) (p v) at h
    rwa [actionHom_E] at h
  have pF : ∀ i v, p' (W.F i v) = W.F i (p' v) := fun i v => by
    have h := p.map_smul (QuantumGroup.F i) v
    change p (W.toWeightLattice.actionHom hq (QuantumGroup.F i) v) =
      W.toWeightLattice.actionHom hq (QuantumGroup.F i) (p v) at h
    rwa [actionHom_F] at h
  exact U.exists_retraction_of_projection p' pmem pid pE pF

end Subrepresentation

end Field

end WeightRepresentation

end Canon
