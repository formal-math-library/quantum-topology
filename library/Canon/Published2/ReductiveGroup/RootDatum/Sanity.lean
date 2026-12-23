import Canon.FockRosly.ClassicalLimit.Sanity
import Canon.Lemmas.LinearAlgebraicGroup.Integration
import Canon.Lemmas.QuantumGroup.ReductiveLieAlgebraExamples
import Canon.Published2.ReductiveGroup.RootDatum

/-!
# Tests for the root datum of a reductive group

* `GL₂` with its diagonal torus has the root datum of `GL₂`, by the matrix units, and not with
  the weights doubled; the root datum of `SL₂` is not one of `GL₂`;
* the weights of `GL₁` are the multiples of the matrix entry; groups that are not connected or not
  closed have no root datum;
* the value of a weight on the coroot `⁅e_i, f_i⁆`, and the Cartan matrix as the values of the
  simple roots;
* the presentation is onto, and it is determined by the weights and the root vectors;
* the data of a quantum group of `G` in the sense of `HadicWeightRep.IsGroupData`;
* the modules of `classicalRep`: the action, the weight spaces, the standard module of `GL₂`, and
  the rational representation of the group of which the module is the differential.
-/

noncomputable section

namespace Published2.ReductiveGroup.RootDatumSanity

open LinearAlgebraicGroup QuantumGroup QuantumGroup.ReductiveDatum

attribute [local instance] LieRing.ofAssociativeRing

section General

variable {n : Type*} [Fintype n] [DecidableEq n] {I : Type*} [Fintype I] {Λ : Type*}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {G T : Subgroup (GL n ℂ)}
  {D : ReductiveDatum I Λ} {w : Λ →+ Module.Dual ℂ (lieSubalgebra G T)}
  {φ : D.lieAlgebra ℂ →ₗ⁅ℂ⁆ lieAlgebra G}

/-- The bracket `⁅e_i, f_i⁆` is the simple coroot: a weight `x` takes the value `⟨x, α_i^∨⟩`. -/
theorem apply_of_eq_lie (h : HasRootDatum G T D w φ) (i : I) {H : lieSubalgebra G T}
    (hH : (H : lieAlgebra G) = ⁅φ (lieAlgebra.e D ℂ i), φ (lieAlgebra.f D ℂ i)⁆) (x : Λ) :
    w x H = D.coroot i x := by
  obtain ⟨H', hH', hw⟩ := h.exists_coweight (D.coroot i)
  rw [← LieHom.map_lie, lieAlgebra.lie_e_f, ← hH'] at hH
  rw [Subtype.ext hH, hw]

/-- The Cartan matrix of the datum is that of the group. -/
theorem root_apply_of_eq_lie (h : HasRootDatum G T D w φ) (i j : I) {H : lieSubalgebra G T}
    (hH : (H : lieAlgebra G) = ⁅φ (lieAlgebra.e D ℂ i), φ (lieAlgebra.f D ℂ i)⁆) :
    w (D.root j) H = D.cartan.cartan i j := by
  rw [apply_of_eq_lie h i hH, D.coroot_root]

/-- The weights separate the elements of the Lie algebra of the torus. -/
theorem eq_of_forall_weight (h : HasRootDatum G T D w φ) {H H' : lieSubalgebra G T}
    (hw : ∀ x, w x H = w x H') : H = H' := by
  obtain ⟨P, hP⟩ := h.isMaximalTorus.1.2.2
  have hspan := span_characterLattice G hP h.isMaximalTorus.1.1
  rw [← h.range_eq] at hspan
  have hall : ∀ l : Module.Dual ℂ (lieSubalgebra G T), l H = l H' := fun l => by
    have hl : l ∈ Submodule.span ℂ (w.range : Set (Module.Dual ℂ (lieSubalgebra G T))) :=
      hspan ▸ Submodule.mem_top
    induction hl using Submodule.span_induction with
    | mem l hl =>
      obtain ⟨x, rfl⟩ := hl
      exact hw x
    | zero => rfl
    | add l m _ _ hl hm => rw [LinearMap.add_apply, LinearMap.add_apply, hl, hm]
    | smul c l _ hl => rw [LinearMap.smul_apply, LinearMap.smul_apply, hl]
  have : FiniteDimensional ℂ (lieSubalgebra G T) :=
    inferInstanceAs (Module.Finite ℂ (lieSubalgebra G T).toSubmodule)
  exact sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun l => by
    rw [map_sub, hall, sub_self])

/-- The presentation is determined by the weights and the root vectors. -/
theorem hom_unique {ψ : D.lieAlgebra ℂ →ₗ⁅ℂ⁆ lieAlgebra G} (h : HasRootDatum G T D w φ)
    (h' : HasRootDatum G T D w ψ) (he : ∀ i, φ (lieAlgebra.e D ℂ i) = ψ (lieAlgebra.e D ℂ i))
    (hf : ∀ i, φ (lieAlgebra.f D ℂ i) = ψ (lieAlgebra.f D ℂ i)) : φ = ψ := by
  refine lieAlgebra.hom_ext D ℂ (fun μ => ?_) he hf
  obtain ⟨H, hH, hw⟩ := h.exists_coweight μ
  obtain ⟨H', hH', hw'⟩ := h'.exists_coweight μ
  rw [← hH, ← hH', eq_of_forall_weight h fun x => (hw x).trans (hw' x).symm]

/-- The coweights span the Lie algebra of the torus. -/
theorem span_coweight (h : HasRootDatum G T D w φ) :
    Submodule.span ℂ {H : lieSubalgebra G T | ∃ μ : Λ →+ ℤ,
      (H : lieAlgebra G) = φ (lieAlgebra.h D ℂ μ) ∧ ∀ x, w x H = μ x} = ⊤ := by
  refine eq_top_iff.2 fun H _ => ?_
  let b := Module.Free.chooseBasis ℤ Λ
  choose c hc hw using fun j => h.exists_coweight (b.coord j).toAddMonoidHom
  have hH : H = ∑ j, w (b j) H • c j := by
    refine eq_of_forall_weight h fun x => ?_
    conv_lhs => rw [← b.sum_repr x]
    rw [map_sum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul, map_smul, hw, LinearMap.smul_apply, smul_eq_mul, mul_comm, zsmul_eq_mul]
    rfl
  rw [hH]
  exact sum_mem fun j _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨(b.coord j).toAddMonoidHom, hc j, hw j⟩)

/-- The presentation is onto the Lie algebra of the group. -/
theorem surjective (h : HasRootDatum G T D w φ) : Function.Surjective φ := by
  rw [← LieHom.range_eq_top, eq_top_iff, ← h.isChevalleyGenerators.2.2.2, LieSubalgebra.lieSpan_le]
  rintro A ((hA | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  · have hle : Submodule.span ℂ {H : lieSubalgebra G T | ∃ μ : Λ →+ ℤ,
        (H : lieAlgebra G) = φ (lieAlgebra.h D ℂ μ) ∧ ∀ x, w x H = μ x} ≤
          φ.range.toSubmodule.comap (lieSubalgebra G T).toSubmodule.subtype :=
      Submodule.span_le.2 fun H ⟨μ, hμ, _⟩ => ⟨_, hμ.symm⟩
    exact hle (span_coweight h ▸ Submodule.mem_top : (⟨A, hA⟩ : lieSubalgebra G T) ∈ _)
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- A form on the weights gives the data of a quantum group of `G` when its values on the simple
roots are those of an invariant form: `(α_i, x) = (α_i, α_i) / 2 * ⟨x, α_i^∨⟩`. -/
theorem isGroupData_iff (h : HasRootDatum G T D w φ)
    (B : LinearMap.BilinForm ℂ (Module.Dual ℂ (lieSubalgebra G T))) :
    HadicWeightRep.IsGroupData G T B (fun i => w (D.root i)) (fun i => φ (lieAlgebra.e D ℂ i))
        (fun i => φ (lieAlgebra.f D ℂ i)) ↔
      ∀ i x, 2 * B (w (D.root i)) (w x) =
        B (w (D.root i)) (w (D.root i)) * D.coroot i x := by
  refine ⟨fun hB i x => ?_, fun hB => ⟨h.isReductive, h.isConnected, h.isMaximalTorus,
    h.isChevalleyGenerators, fun i H hH l => ?_⟩⟩
  · obtain ⟨H, hH, hw⟩ := h.exists_coweight (D.coroot i)
    rw [← lieAlgebra.lie_e_f, LieHom.map_lie] at hH
    rw [hB.2.2.2.2 i H hH, hw]
  · obtain ⟨P, hP⟩ := h.isMaximalTorus.1.2.2
    have hl : l ∈ Submodule.span ℂ (w.range : Set (Module.Dual ℂ (lieSubalgebra G T))) := by
      rw [h.range_eq, span_characterLattice G hP h.isMaximalTorus.1.1]
      exact Submodule.mem_top
    induction hl using Submodule.span_induction with
    | mem l hl =>
      obtain ⟨x, rfl⟩ := hl
      rw [hB, apply_of_eq_lie h i hH]
    | zero => simp
    | add l m _ _ hl hm => rw [map_add, mul_add, hl, hm, LinearMap.add_apply, mul_add]
    | smul c l _ hl =>
      rw [map_smul, smul_eq_mul, mul_left_comm, hl, LinearMap.smul_apply, smul_eq_mul,
        mul_left_comm]

/-- A group with roots has no root datum with the zero map as presentation. -/
theorem not_hasRootDatum_zero [Nonempty I] : ¬ HasRootDatum G T D w 0 := fun h =>
  (h.isChevalleyGenerators.2.1 (Classical.arbitrary I)).2.1.h_ne_zero (by simp)

/-- Different weights are different characters. -/
theorem injective (h : HasRootDatum G T D w φ) : Function.Injective w := by
  refine (injective_iff_map_eq_zero w).2 fun x hx => ?_
  refine (Module.forall_dual_apply_eq_zero_iff ℤ x).1 fun l => ?_
  obtain ⟨H, -, hw⟩ := h.exists_coweight l.toAddMonoidHom
  have e := hw x
  rw [hx, LinearMap.zero_apply] at e
  exact_mod_cast e.symm

/-- The weight lattices of two root data of one group are isomorphic. -/
theorem finrank_eq {I' Λ' : Type*} [Fintype I'] [AddCommGroup Λ'] [Module.Free ℤ Λ']
    [Module.Finite ℤ Λ'] {D' : ReductiveDatum I' Λ'}
    {w' : Λ' →+ Module.Dual ℂ (lieSubalgebra G T)} {φ' : D'.lieAlgebra ℂ →ₗ⁅ℂ⁆ lieAlgebra G}
    (h : HasRootDatum G T D w φ) (h' : HasRootDatum G T D' w' φ') :
    Module.finrank ℤ Λ = Module.finrank ℤ Λ' := by
  have e := (w.ofInjective (injective h)).trans
    ((AddEquiv.addSubgroupCongr (h.range_eq.trans h'.range_eq.symm)).trans
      (w'.ofInjective (injective h')).symm)
  exact e.toIntLinearEquiv.finrank_eq

variable {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  {ρ : lieAlgebra G →ₗ⁅ℂ⁆ Module.End ℂ V}

/-- The elements of the Lie algebra of the datum act as their images. -/
theorem classicalRep_ι_apply (h : HasRootDatum G T D w φ)
    (hρ : ⨆ x : Λ, ⨅ H : lieSubalgebra G T, Module.End.eigenspace (ρ H) (w x H) = ⊤)
    (a : D.lieAlgebra ℂ) (v : V) :
    (h.classicalRep ρ hρ).ρ (envelopingAlgebra.ι D ℂ a) v = ρ (φ a) v :=
  LinearMap.congr_fun (envelopingAlgebra.lift_ι D ℂ (ρ.comp φ) a) v

/-- The weight spaces are those of the Lie algebra of the torus. -/
theorem mem_weight_classicalRep (h : HasRootDatum G T D w φ)
    (hρ : ⨆ x : Λ, ⨅ H : lieSubalgebra G T, Module.End.eigenspace (ρ H) (w x H) = ⊤)
    (x : Λ) (v : (h.classicalRep ρ hρ).V) :
    v ∈ (h.classicalRep ρ hρ).weight x ↔
      ∀ H : lieSubalgebra G T, ρ H (v : V) = w x H • (v : V) := by
  refine envelopingAlgebra.mem_weightSpace.trans
    ⟨fun hv H => ?_, fun hv μ => ?_⟩
  · have hH : H ∈ Submodule.span ℂ {H : lieSubalgebra G T | ∃ μ : Λ →+ ℤ,
        (H : lieAlgebra G) = φ (lieAlgebra.h D ℂ μ) ∧ ∀ x, w x H = μ x} :=
      span_coweight h ▸ Submodule.mem_top
    induction hH using Submodule.span_induction with
    | mem H hH =>
      obtain ⟨μ, hμ, hw⟩ := hH
      rw [hμ, hw]
      exact (classicalRep_ι_apply h hρ _ v).symm.trans (hv μ)
    | zero =>
      rw [map_zero, zero_smul]
      exact LinearMap.congr_fun (map_zero ρ) v
    | add H H' _ _ hH hH' =>
      rw [map_add, add_smul, ← hH, ← hH']
      exact LinearMap.congr_fun (map_add ρ (H : lieAlgebra G) H') v
    | smul c H _ hH =>
      rw [map_smul, smul_assoc, ← hH]
      exact LinearMap.congr_fun (map_smul ρ c (H : lieAlgebra G)) v
  · obtain ⟨H, hH, hw⟩ := h.exists_coweight μ
    refine (classicalRep_ι_apply h hρ _ v).trans ?_
    rw [← hH, hv, hw]

/-- The module comes from a rational representation of the group. -/
theorem exists_representation (h : HasRootDatum G T D w φ)
    (hρ : ⨆ x : Λ, ⨅ H : lieSubalgebra G T, Module.End.eigenspace (ρ H) (w x H) = ⊤) :
    ∃ R : Representation ℂ G V, IsRational G R ∧ IsDifferential G R ρ := by
  refine isIntegrable_of_iSup_torusEigen h.isReductive h.isConnected h.isMaximalTorus ρ
    (eq_top_iff.2 (hρ.ge.trans (iSup_le fun x => ?_)))
  exact le_iSup₂_of_le (w x) (h.range_eq ▸ ⟨x, rfl⟩) le_rfl

end General

section RankOne

open HadicWeightRep

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {D : ReductiveDatum I Λ}

/-- The group `{1, -1}` has no root datum, as it is not connected. -/
theorem not_hasRootDatum_signGroup
    {w : Λ →+ Module.Dual ℂ (lieSubalgebra (Subgroup.zpowers (-1 : GL (Fin 1) ℂ)) ⊥)}
    {φ : D.lieAlgebra ℂ →ₗ⁅ℂ⁆ lieAlgebra (Subgroup.zpowers (-1 : GL (Fin 1) ℂ))} :
    ¬ HasRootDatum (Subgroup.zpowers (-1 : GL (Fin 1) ℂ)) ⊥ D w φ := fun h => by
  have := finite_zpowers_neg_one (n := Fin 1)
  exact not_isConnected_zariski_of_finite _ zpowers_neg_one_ne_bot h.isConnected

/-- An infinite proper subgroup of `GL₁` has no root datum, as it is not closed. -/
theorem not_hasRootDatum_of_infinite {G : Subgroup (GL (Fin 1) ℂ)}
    (hinf : (G : Set (GL (Fin 1) ℂ)).Infinite) (hne : G ≠ ⊤)
    {w : Λ →+ Module.Dual ℂ (lieSubalgebra G ⊥)} {φ : D.lieAlgebra ℂ →ₗ⁅ℂ⁆ lieAlgebra G} :
    ¬ HasRootDatum G ⊥ D w φ := fun h =>
  not_isClosed_zariski_of_infinite_one hinf
    (fun e => hne (SetLike.coe_injective (e.trans Subgroup.coe_top.symm))) h.isReductive.1

/-- For `GL₁` the generator of the weight lattice is the matrix entry, up to sign. -/
theorem weight_gl1 {D : ReductiveDatum I ℤ}
    {w : ℤ →+ Module.Dual ℂ (lieSubalgebra (⊤ : Subgroup (GL (Fin 1) ℂ)) ⊤)}
    {φ : D.lieAlgebra ℂ →ₗ⁅ℂ⁆ lieAlgebra (⊤ : Subgroup (GL (Fin 1) ℂ))}
    (h : HasRootDatum ⊤ ⊤ D w φ) (H : lieSubalgebra (⊤ : Subgroup (GL (Fin 1) ℂ)) ⊤) :
    w 1 H = Matrix.trace (H.1 : Matrix (Fin 1) (Fin 1) ℂ) ∨
      w 1 H = -Matrix.trace (H.1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  have hP : ∀ t ∈ wholeGroup, ((1 * t * 1⁻¹ : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ).IsDiag :=
    fun _ _ => Matrix.isDiag_of_subsingleton _
  have hε : ∀ H : lieSubalgebra wholeGroup wholeGroup, torusWeight wholeGroup wholeGroup 1 0 H =
      Matrix.trace ((H : lieAlgebra wholeGroup) : Matrix (Fin 1) (Fin 1) ℂ) := fun H => by
    rw [torusWeight_apply, diagEntry_apply, Matrix.trace_fin_one]
    simp
  obtain ⟨m, hm⟩ : torusWeight wholeGroup wholeGroup 1 0 ∈ w.range :=
    h.range_eq ▸ torusWeight_mem_characterLattice _ hP isClosed_zariski_top 0
  obtain ⟨k, hk⟩ := exists_eq_sum_torusWeight wholeGroup hP
    isClosed_zariski_top (h.range_eq ▸ ⟨1, rfl⟩ : w 1 ∈ characterLattice wholeGroup wholeGroup)
  rw [Fin.sum_univ_one] at hk
  have hmk : m * k 0 = 1 := by
    have h1 := LinearMap.congr_fun hm ⟨⟨1, RepresentationSanity.mem_lieAlgebra_top 1⟩,
      RepresentationSanity.mem_lieAlgebra_top 1⟩
    rw [← mul_one m, ← smul_eq_mul, map_zsmul, hk, hε] at h1
    simp [hε] at h1
    exact_mod_cast h1
  rw [hk, LinearMap.smul_apply, hε]
  rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one_right m hmk) with h1 | h1 <;> simp [h1]

end RankOne

section GeneralLinear

open HadicWeightRep RepresentationSanity lieAlgebra

/-- Chevalley generators with another index set. -/
private theorem isChevalleyGenerators_comp {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    {H : LieSubalgebra ℂ L} {ι κ : Type*} [Fintype ι] [Fintype κ] (σ : κ ≃ ι)
    {α : ι → Module.Dual ℂ H} {e f : ι → L} (h : H.IsChevalleyGenerators α e f) :
    H.IsChevalleyGenerators (α ∘ σ) (e ∘ σ) (f ∘ σ) := by
  refine ⟨⟨h.1.1, fun i => h.1.2.1 _, h.1.2.2.1.comp σ σ.injective, fun β hβ => ?_⟩,
    fun i => h.2.1 _, fun i j hij => h.2.2.1 _ _ (σ.injective.ne hij), ?_⟩
  · obtain ⟨c, hc, hβ⟩ := h.1.2.2.2 β hβ
    refine ⟨c ∘ σ, hc.imp (fun hc i => hc _) fun hc i => hc _, ?_⟩
    rw [hβ]
    exact (σ.sum_comp fun i => c i • α i).symm
  · rw [σ.surjective.range_comp, σ.surjective.range_comp]
    exact h.2.2.2

/-- The weight `(a, b)` of `GL₂` is `a` times the first diagonal entry and `b` times the second. -/
def gl2Weight : ℤ × ℤ →+ Module.Dual ℂ (lieSubalgebra glPair diagPair) :=
  (zmultiplesHom _ (entryForm 0)).coprod (zmultiplesHom _ (entryForm 1))

theorem gl2Weight_apply (x : ℤ × ℤ) :
    gl2Weight x = x.1 • entryForm 0 + x.2 • entryForm 1 := by
  simp [gl2Weight]

/-- The presentation of the Lie algebra of `GL₂` by the matrix units. -/
def gl2Hom : gl2.lieAlgebra ℂ →ₗ⁅ℂ⁆ lieAlgebra glPair where
  toFun x := ⟨gl2Rep ℂ x, mem_lieAlgebra_top _⟩
  map_add' x y := Subtype.ext (map_add (gl2Rep ℂ) x y)
  map_smul' c x := Subtype.ext (map_smul (gl2Rep ℂ) c x)
  map_lie' {x y} := Subtype.ext ((gl2Rep ℂ).map_lie x y)

theorem gl2Hom_e (i : Fin 1) : gl2Hom (lieAlgebra.e gl2 ℂ i) = pairUnit 0 1 :=
  Subtype.ext ((gl2Rep_e ℂ i).trans (by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [pairUnit]))

theorem gl2Hom_f (i : Fin 1) : gl2Hom (lieAlgebra.f gl2 ℂ i) = pairUnit 1 0 :=
  Subtype.ext ((gl2Rep_f ℂ i).trans (by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [pairUnit]))

/-- `GL₂` with the diagonal torus has the root datum of `GL₂`. -/
theorem hasRootDatum_gl2 : HasRootDatum glPair diagPair gl2 gl2Weight gl2Hom :=
  { isReductive := BasicSanity.isReductive_top
    isConnected := isConnected_zariski_top
    isMaximalTorus := TorusSanity.isMaximalTorus_top_diagonalSubgroup _ rfl
    range_eq := by
      have hT := TorusSanity.isMaximalTorus_top_diagonalSubgroup (n := Fin 2) _ rfl
      have hP : ∀ t ∈ diagPair, ((1 * t * 1⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).IsDiag :=
        fun t ht => by
          rw [one_mul, inv_one, mul_one]
          exact ht
      have hw : ∀ a, torusWeight glPair diagPair 1 a = entryForm a := fun a => LinearMap.ext fun H => by
        rw [torusWeight_apply, diagEntry_apply]
        simp [entryForm_apply]
      refine le_antisymm ?_ fun l hl => ?_
      · rintro _ ⟨x, rfl⟩
        rw [gl2Weight_apply]
        exact add_mem (zsmul_mem (hw 0 ▸ torusWeight_mem_characterLattice _ hP hT.1.1 0) _)
          (zsmul_mem (hw 1 ▸ torusWeight_mem_characterLattice _ hP hT.1.1 1) _)
      · obtain ⟨k, rfl⟩ := exists_eq_sum_torusWeight glPair hP hT.1.1 hl
        exact ⟨(k 0, k 1), by simp [gl2Weight_apply, hw, Int.cast_smul_eq_zsmul]⟩
    isChevalleyGenerators := by
      have h := isChevalleyGenerators_comp (Equiv.ofUnique (Fin 1) Unit) isChevalleyGenerators_pairUnit
      convert h using 1
      · funext i
        simp [gl2Weight_apply, gl2, pairRoot, sub_eq_add_neg]
      · exact funext gl2Hom_e
      · exact funext gl2Hom_f
    exists_coweight := fun μ => by
      refine ⟨lieSubalgebraDiagonalEquiv (Fin 2) ![(μ (1, 0) : ℂ), (μ (0, 1) : ℂ)],
        Subtype.ext ?_, fun x => ?_⟩
      · rw [coe_diagonalEquiv]
        refine Eq.trans ?_ (gl2Rep_h ℂ μ).symm
        ext a b
        fin_cases a <;> fin_cases b <;> simp
      · have hx : x = x.1 • ((1, 0) : ℤ × ℤ) + x.2 • ((0, 1) : ℤ × ℤ) := by simp
        rw [gl2Weight_apply]
        conv_rhs => rw [hx, map_add, map_zsmul, map_zsmul]
        simp [entryForm_apply, coe_diagonalEquiv] }

/-- It has not with the weights doubled. -/
theorem not_hasRootDatum_double : ¬ HasRootDatum glPair diagPair gl2 (2 • gl2Weight) gl2Hom := by
  intro h
  obtain ⟨H, hH, hw⟩ := h.exists_coweight (AddMonoidHom.fst ℤ ℤ)
  obtain ⟨H', hH', hw'⟩ := hasRootDatum_gl2.exists_coweight (AddMonoidHom.fst ℤ ℤ)
  obtain rfl : H = H' := Subtype.ext (hH.trans hH'.symm)
  have h1 := hw (1, 0)
  rw [AddMonoidHom.smul_apply, LinearMap.smul_apply, hw'] at h1
  norm_num at h1

/-- The root datum of `SL₂` is not one of `GL₂`. -/
theorem not_hasRootDatum_sl2 (w : ℤ →+ Module.Dual ℂ (lieSubalgebra glPair diagPair))
    (φ : sl2.lieAlgebra ℂ →ₗ⁅ℂ⁆ lieAlgebra glPair) : ¬ HasRootDatum glPair diagPair sl2 w φ :=
  fun h => by
    have e := finrank_eq hasRootDatum_gl2 h
    simp at e

/-- The standard module `ℂ²` of the Lie algebra of `GL₂` has integral weights. -/
theorem iSup_definingHom : ⨆ x : ℤ × ℤ, ⨅ H : lieSubalgebra glPair diagPair,
    Module.End.eigenspace (definingHom glPair H) (gl2Weight x H) = ⊤ := by
  have key : ∀ k : Fin 2, ∀ H : lieSubalgebra glPair diagPair,
      definingHom glPair H (Pi.single k 1) = entryForm k H • Pi.single k 1 := fun k H => by
    obtain ⟨d, rfl⟩ := (lieSubalgebraDiagonalEquiv (Fin 2)).surjective H
    rw [definingHom_apply, entryForm_apply, coe_diagonalEquiv, Matrix.toLin'_apply,
      Matrix.diagonal_mulVec_single, Matrix.diagonal_apply_eq, ← Pi.single_smul, smul_eq_mul]
  refine eq_top_iff.2 fun v _ => ?_
  have hv : v = v 0 • Pi.single (0 : Fin 2) (1 : ℂ) + v 1 • Pi.single (1 : Fin 2) (1 : ℂ) := by
    ext j
    fin_cases j <;> simp
  rw [hv]
  refine add_mem (Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem (1, 0) ?_))
    (Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem (0, 1) ?_))
  · refine (Submodule.mem_iInf _).2 fun H => Module.End.mem_eigenspace_iff.2 ?_
    rw [key, gl2Weight_apply]
    simp
  · refine (Submodule.mem_iInf _).2 fun H => Module.End.mem_eigenspace_iff.2 ?_
    rw [key, gl2Weight_apply]
    simp

/-- The standard module of `GL₂` as an object of `Rep(GL₂)`: the raising operator sends the second
basis vector to the first one, and kills the first one. -/
theorem classicalRep_definingHom (i : Fin 1) (v : Fin 2 → ℂ) :
    (hasRootDatum_gl2.classicalRep (definingHom glPair) iSup_definingHom).ρ
      (envelopingAlgebra.ι gl2 ℂ (lieAlgebra.e gl2 ℂ i)) v = ![v 1, 0] := by
  refine (classicalRep_ι_apply hasRootDatum_gl2 iSup_definingHom _ v).trans ?_
  rw [gl2Hom_e, definingHom_apply]
  refine funext fun (j : Fin 2) => ?_
  fin_cases j <;> simp [pairUnit, Matrix.mulVec, dotProduct]

end GeneralLinear

end Published2.ReductiveGroup.RootDatumSanity

end
