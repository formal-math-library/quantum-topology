/-
Tests for the representations of a reductive group as weight representations at `q = 1`.
-/
import Canon.Lemmas.LinearAlgebraicGroup.CharacterLattice
import Canon.Lemmas.Published5.ClassicalRep.LieAction
import Canon.Lemmas.Published5.GroupRootDatum.Natural
import Canon.Lemmas.QuantumGroup.ClassicalRepModels
import Canon.Published5.ClassicalRep
import Canon.Published5.GroupRootDatum.Sanity
import Canon.QuantumGroup.ClassicalRep
import Canon.QuantumGroup.LusztigRepLocallyFinite
import Mathlib.Algebra.Lie.DirectSum

/-!
# Tests for `Published5.IsRootDatumOf.classicalRep`

* The source's category `Rep(G)`: the modules that are allowed are the objects of the library's
  category over the enveloping algebra.
* The action: `E_i`, `F_i` and `[K_i; 0 choose 1]` act as the Chevalley generators and the coroots,
  the divided powers as powers divided by the factorial, and the degree is the weight for the torus.
* The category `Rep_q(G)` at `q = 1`: the maps between such objects are the maps of representations,
  and the objects are, up to isomorphism, all the locally finite-dimensional ones.
* The examples: the natural module of every group of matrices satisfies the condition on the
  weights, and for `SL₂` it has the expected matrices and degrees; sums of any family of
  representations, also of an infinite one.
* What fails: a line on which a torus acts by half a character, and the Verma module of `SL₂`, which
  is not locally finite-dimensional.
-/

namespace Published5.ClassicalRepSanity

open LinearAlgebraicGroup QuantumGroup ReductiveDatum.lieAlgebra ReductiveDatum CategoryTheory
  GroupRootDatum DirectSum

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : Type*} [Fintype n] [DecidableEq n] {G T : Subgroup (GL n ℂ)} {I : Type*} [Fintype I]
  {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {κ : LinearMap.BilinForm ℂ (lieAlgebra G)} {D : ReductiveDatum I Λ}
  {d : Λ →+ Module.Dual ℂ (lieSubalgebra G T)} {φ : D.lieAlgebra ℂ →ₗ⁅ℂ⁆ lieAlgebra G}
  {b : Λ →+ Λ →+ ℂ} (R : IsRootDatumOf G T κ D d φ b)

include R in
/-- A representation of the Lie algebra of the root datum is a module of the Lie algebra of the
group. -/
theorem exists_lieModule {V : Type} [AddCommGroup V] [Module ℂ V]
    (σ : D.lieAlgebra ℂ →ₗ⁅ℂ⁆ Module.End ℂ V) :
    ∃ (_ : LieRingModule (lieAlgebra G) V) (_ : LieModule ℂ (lieAlgebra G) V),
      ∀ x v, ⁅φ x, v⁆ = σ x v := by
  let φ' := LieEquiv.ofBijective φ R.bijective
  let f := σ.comp φ'.symm.toLieHom
  let _ := LieRingModule.compLieHom V f
  exact ⟨_, LieModule.compLieHom V f, fun x v => congrArg (fun y => σ y v) (φ'.symm_apply_apply x)⟩

variable (V : Type) [AddCommGroup V] [Module ℂ V] [LieRingModule (lieAlgebra G) V]
  [LieModule ℂ (lieAlgebra G) V]

include R in
/-- The weights for the torus are the weights for the coweights. -/
theorem mem_weightSpace_iff (hT : IsMaximalTorus G T) (x : Λ) (v : V) :
    v ∈ LieModule.weightSpace V (d x) ↔ ∀ μ, ⁅φ (h D ℂ μ), v⁆ = (μ x : ℂ) • v := by
  obtain ⟨t, hφ, ht⟩ := GroupRootDatumSanity.exists_coweightVector R
  refine (LieModule.mem_weightSpace (d x) v).trans ⟨fun hv μ => ?_, fun hv u => ?_⟩
  · rw [hφ, ← ht]
    exact hv (t μ)
  · have key : ∀ μ, ⁅t μ, v⁆ = d x (t μ) • v := fun μ => by
      rw [ht, ← hv, hφ]
      rfl
    rw [eq_sum_coweight hT R.range_weight ht u]
    simp only [sum_lie, smul_lie, key, map_sum, map_smul, Finset.sum_smul, smul_eq_mul, smul_smul]

include R in
/-- **The objects of `Rep(G)`.**  The modules that are locally finite-dimensional, with characters
of the torus as weights, are those of the category `Rep(G)` over the enveloping algebra. -/
theorem exists_classicalRep_iff (hT : IsMaximalTorus G T) :
    ((∀ v : V, ∃ N : LieSubmodule ℂ (lieAlgebra G) V, v ∈ N ∧ Module.Finite ℂ N) ∧
      ⨆ l ∈ characterLattice G T, LieModule.weightSpace V l = ⊤) ↔
      ∃ (X : ClassicalRep D ℂ) (e : X.V ≃ₗ[ℂ] V),
        ∀ x v, e (X.ρ (envelopingAlgebra.ι D ℂ x) v) = ⁅φ x, e v⁆ := by
  constructor
  · rintro ⟨hfin, hV⟩
    exact ⟨⟨V, envelopingAction φ V, exists_finite_envelopingAction_mem V φ hfin,
      (iSup_congr fun x => (R.weightSpace_eq V hV x).symm).trans (R.iSup_weightSpace V hV)⟩,
      LinearEquiv.refl ℂ V, fun x v => envelopingAction_ι V x v⟩
  · rintro ⟨X, e, he⟩
    refine ⟨fun v => ?_, ?_⟩
    · obtain ⟨N, hv, hN, hρ⟩ := X.locallyFinite (e.symm v)
      refine ⟨{ N.map e.toLinearMap with lie_mem := ?_ }, ⟨_, hv, e.apply_symm_apply v⟩,
        (inferInstance : Module.Finite ℂ (N.map e.toLinearMap))⟩
      rintro g _ ⟨w, hw, rfl⟩
      obtain ⟨y, rfl⟩ := R.bijective.2 g
      exact ⟨_, hρ _ w hw, he y w⟩
    · refine eq_top_iff.2 fun v _ => ?_
      have hle : ⨆ x, envelopingAlgebra.weightSpace D ℂ X.ρ x ≤
          (⨆ l ∈ characterLattice G T, LieModule.weightSpace V l).toSubmodule.comap
            e.toLinearMap := iSup_le fun x w hw =>
        le_iSup₂ (f := fun l (_ : l ∈ characterLattice G T) => LieModule.weightSpace V l) (d x)
          (R.range_weight ▸ ⟨x, rfl⟩) ((mem_weightSpace_iff R V hT x (e w)).2 fun μ => by
            rw [← he, envelopingAlgebra.mem_weightSpace.1 hw, map_smul])
      have h := hle (X.iSup_weightSpace ▸ Submodule.mem_top : e.symm v ∈ _)
      rwa [Submodule.mem_comap, LinearEquiv.coe_coe, e.apply_symm_apply] at h

variable (hfin : ∀ v : V, ∃ N : LieSubmodule ℂ (lieAlgebra G) V, v ∈ N ∧ Module.Finite ℂ N)
  (hV : ⨆ l ∈ characterLattice G T, LieModule.weightSpace V l = ⊤)

/-- `E_i` acts as the Chevalley generator `e_i`. -/
theorem E_apply (i : I) (v : V) :
    (R.classicalRep V hfin hV).ρ (RestrictedUq.E D.latticeDatum ℂ 1 i 1) v = ⁅φ (e D ℂ i), v⁆ := by
  change envelopingAction φ V (D.quantumFrobenius 1 _) v = _
  rw [quantumFrobenius_one_E, envelopingAlgebra.E_one, envelopingAction_ι]

/-- `F_i` acts as the Chevalley generator `f_i`. -/
theorem F_apply (i : I) (v : V) :
    (R.classicalRep V hfin hV).ρ (RestrictedUq.F D.latticeDatum ℂ 1 i 1) v = ⁅φ (f D ℂ i), v⁆ := by
  change envelopingAction φ V (D.quantumFrobenius 1 _) v = _
  rw [quantumFrobenius_one_F, envelopingAlgebra.F_one, envelopingAction_ι]

/-- `[K_i; 0 choose 1]` acts as the coroot. -/
theorem kBinomial_apply (i : I) (v : V) :
    (R.classicalRep V hfin hV).ρ (RestrictedUq.kBinomial D.latticeDatum ℂ 1 i 0 1) v =
      ⁅φ (h D ℂ (D.coroot i)), v⁆ := by
  change envelopingAction φ V (D.quantumFrobenius 1 _) v = _
  rw [quantumFrobenius_one_kBinomial, envelopingAction_ι]

/-- The divided powers are the powers divided by the factorial. -/
theorem factorial_smul_E_apply (i : I) (r : ℕ) (v : V) :
    (r.factorial : ℂ) • (R.classicalRep V hfin hV).ρ (RestrictedUq.E D.latticeDatum ℂ 1 i r) v =
      (LieModule.toEnd ℂ (lieAlgebra G) V (φ (e D ℂ i)) ^ r) v := by
  change (r.factorial : ℂ) • envelopingAction φ V (D.quantumFrobenius 1 _) v = _
  rw [quantumFrobenius_one_E, envelopingAlgebra.E, map_smul, LinearMap.smul_apply, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 r.factorial_ne_zero), one_smul, map_pow]
  rw [show envelopingAction φ V (envelopingAlgebra.ι D ℂ (e D ℂ i)) =
    LieModule.toEnd ℂ (lieAlgebra G) V (φ (e D ℂ i)) from
      LinearMap.ext fun v => envelopingAction_ι V _ v]

/-- The degree of a vector is its weight for the torus. -/
theorem mem_weight_iff (x : Λ) (v : V) :
    v ∈ (R.classicalRep V hfin hV).weight x ↔
      ∀ t : lieSubalgebra G T, ⁅(t : lieAlgebra G), v⁆ = d x t • v :=
  LieModule.mem_weightSpace (d x) v

/-- **The maps of `Rep_q(G)` at `q = 1` are the maps of representations.** -/
theorem mem_homSubmodule_iff (W : Type) [AddCommGroup W] [Module ℂ W]
    [LieRingModule (lieAlgebra G) W] [LieModule ℂ (lieAlgebra G) W]
    (hfin' : ∀ w : W, ∃ N : LieSubmodule ℂ (lieAlgebra G) W, w ∈ N ∧ Module.Finite ℂ N)
    (hW : ⨆ l ∈ characterLattice G T, LieModule.weightSpace W l = ⊤) (g : V →ₗ[ℂ] W) :
    g ∈ LusztigRep.homSubmodule (R.classicalRep V hfin hV) (R.classicalRep W hfin' hW) ↔
      ∀ (x : lieAlgebra G) (v : V), g ⁅x, v⁆ = ⁅x, g v⁆ := by
  refine ⟨fun hg x v => ?_, fun hg => ⟨fun a => ?_, fun x (v : V) hv => ?_⟩⟩
  · obtain ⟨y, rfl⟩ := R.bijective.2 x
    let S : LieSubalgebra ℂ (D.lieAlgebra ℂ) :=
      { carrier := {y | ∀ v, g ⁅φ y, v⁆ = ⁅φ y, g v⁆}
        add_mem' := fun ha hb v => by rw [map_add, add_lie, map_add, ha, hb, add_lie]
        zero_mem' := fun v => by rw [map_zero, zero_lie, map_zero, zero_lie]
        smul_mem' := fun c y hy v => by rw [map_smul, smul_lie, map_smul, hy, smul_lie]
        lie_mem' := fun ha hb v => by
          rw [LieHom.map_lie, lie_lie, map_sub, ha, hb, hb, ha, lie_lie] }
    refine mem_of_generators D ℂ S (fun μ v => ?_) (fun i v => ?_) (fun i v => ?_) y v
    · obtain ⟨t, ht, -⟩ := R.apply_h μ
      refine LinearMap.congr_fun (f := g ∘ₗ LieModule.toEnd ℂ (lieAlgebra G) V (φ (h D ℂ μ)))
        (g := LieModule.toEnd ℂ (lieAlgebra G) W (φ (h D ℂ μ)) ∘ₗ g)
        ((R.classicalRep V hfin hV).linearMap_ext fun x (u : V) hu => ?_) v
      change g ⁅φ (h D ℂ μ), u⁆ = ⁅φ (h D ℂ μ), g u⁆
      rw [ht, (mem_weight_iff R V hfin hV x u).1 hu t,
        (mem_weight_iff R W hfin' hW x (g u)).1 (hg.2 x u hu) t, map_smul]
    · rw [← E_apply R V hfin hV, ← E_apply R W hfin' hW]
      exact LinearMap.congr_fun (hg.1 _) v
    · rw [← F_apply R V hfin hV, ← F_apply R W hfin' hW]
      exact LinearMap.congr_fun (hg.1 _) v
  · exact envelopingAlgebra.isRepHom_of_generators (ρ := envelopingAction φ V)
      (σ := envelopingAction φ W) g (fun μ v => by rw [envelopingAction_ι, envelopingAction_ι, hg])
      (fun i v => by rw [envelopingAction_ι, envelopingAction_ι, hg])
      (fun i v => by rw [envelopingAction_ι, envelopingAction_ι, hg]) (D.quantumFrobenius 1 a)
  · refine (mem_weight_iff R W hfin' hW x (g v)).2 fun t => ?_
    rw [← hg, (mem_weight_iff R V hfin hV x v).1 hv t, map_smul]

/-- The object is locally finite-dimensional. -/
theorem isLocallyFiniteDim_classicalRep :
    LusztigRep.isLocallyFiniteDim D ℂ 1 (R.classicalRep V hfin hV) := fun v => by
  obtain ⟨N, hv, hN, hρ⟩ := exists_finite_envelopingAction_mem V φ hfin v
  refine ⟨N, hv, hN, fun a => hρ _, ?_⟩
  refine (envelopingAlgebra.le_iSup_inf_weightSpace (envelopingAction φ V) ?_ N
    fun μ => hρ _).trans (iSup_mono fun x => inf_le_inf_left N (R.weightSpace_eq V hV x).ge)
  exact (iSup_congr fun x => (R.weightSpace_eq V hV x).symm).trans (R.iSup_weightSpace V hV)

/-- **Every locally finite-dimensional object of `Rep_q(G)` at `q = 1` is a classical
representation.** -/
theorem exists_iso_classicalRep (hT : IsMaximalTorus G T) (M : LusztigRep D ℂ 1)
    (hM : LusztigRep.isLocallyFiniteDim D ℂ 1 M) :
    ∃ (_ : LieRingModule (lieAlgebra G) M.V) (_ : LieModule ℂ (lieAlgebra G) M.V)
      (hfin : ∀ v : M.V, ∃ N : LieSubmodule ℂ (lieAlgebra G) M.V, v ∈ N ∧ Module.Finite ℂ N)
      (hV : ⨆ l ∈ characterLattice G T, LieModule.weightSpace M.V l = ⊤),
      Nonempty (M ≅ R.classicalRep M.V hfin hV) := by
  obtain ⟨σ, hh, he, hf⟩ := M.exists_lieHom
  obtain ⟨_, _, hσ⟩ := exists_lieModule R σ
  have hle : ∀ x, M.weight x ≤ (LieModule.weightSpace M.V (d x)).toSubmodule := fun x v hv =>
    (mem_weightSpace_iff R M.V hT x v).2 fun μ => by
      rw [hσ, hh, M.coweightAction_of_mem μ hv]
  have hfin : ∀ v : M.V, ∃ N : LieSubmodule ℂ (lieAlgebra G) M.V, v ∈ N ∧ Module.Finite ℂ N := by
    intro v
    obtain ⟨N, hv, hN, hρ, hgr⟩ := hM v
    refine ⟨{ N with lie_mem := fun {g w} hw => ?_ }, hv, hN⟩
    obtain ⟨y, rfl⟩ := R.bijective.2 g
    let S : LieSubalgebra ℂ (D.lieAlgebra ℂ) :=
      { carrier := {y | ∀ w ∈ N, σ y w ∈ N}
        add_mem' := fun ha hb w hw => by
          rw [map_add, LinearMap.add_apply]; exact N.add_mem (ha w hw) (hb w hw)
        zero_mem' := fun w _ => by rw [map_zero]; exact N.zero_mem
        smul_mem' := fun c y hy w hw => by
          rw [map_smul, LinearMap.smul_apply]; exact N.smul_mem c (hy w hw)
        lie_mem' := fun ha hb w hw => by
          rw [LieHom.map_lie, Ring.lie_def, LinearMap.sub_apply]
          exact N.sub_mem (ha _ (hb w hw)) (hb _ (ha w hw)) }
    refine hσ y w ▸ mem_of_generators D ℂ S (fun μ w hw => ?_) (fun i w hw => ?_)
      (fun i w hw => ?_) y w hw
    · have h : N ≤ N.comap (M.coweightAction μ) := hgr.trans (iSup_le fun x u hu => by
        rw [Submodule.mem_comap, M.coweightAction_of_mem μ hu.2]
        exact N.smul_mem _ hu.1)
      rw [hh]
      exact h hw
    · rw [he]
      exact hρ _ w hw
    · rw [hf]
      exact hρ _ w hw
  have hV : ⨆ l ∈ characterLattice G T, LieModule.weightSpace M.V l = ⊤ := by
    rw [← LieSubmodule.toSubmodule_eq_top, ← top_le_iff, ← M.iSup_weight]
    refine iSup_le fun x => (hle x).trans ?_
    exact le_iSup₂ (f := fun l (_ : l ∈ characterLattice G T) => LieModule.weightSpace M.V l) (d x)
      (R.range_weight ▸ ⟨x, rfl⟩)
  have hwt : ∀ x, M.weight x = (R.classicalRep M.V hfin hV).weight x := fun x =>
    (eq_weightSpace_of_le (envelopingAction φ M.V)
      (fun x => (hle x).trans (R.weightSpace_eq M.V hV x).le) M.iSup_weight x).trans
        (R.weightSpace_eq M.V hV x).symm
  have hρ : M.ρ = (R.classicalRep M.V hfin hV).ρ := RestrictedUq.algHom_ext_one
    (fun i => (he i).symm.trans (LinearMap.ext fun v =>
      (hσ _ v).symm.trans (E_apply R M.V hfin hV i v).symm))
    (fun i => (hf i).symm.trans (LinearMap.ext fun v =>
      (hσ _ v).symm.trans (F_apply R M.V hfin hV i v).symm))
    fun μ => (M.K_eq_one μ).trans ((R.classicalRep M.V hfin hV).K_eq_one μ).symm
  exact ⟨_, _, hfin, hV, ⟨⟨⟨LinearMap.id, fun a => congrFun (congrArg DFunLike.coe hρ) a,
    fun x v hv => hwt x ▸ hv⟩, ⟨LinearMap.id, fun a => (congrFun (congrArg DFunLike.coe hρ) a).symm,
      fun x v hv => (hwt x).symm ▸ hv⟩, rfl, rfl⟩⟩⟩

/-- **Sums.**  The sum of any family of representations is a representation. -/
theorem directSum {ι : Type} {W : ι → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    [∀ i, LieRingModule (lieAlgebra G) (W i)] [∀ i, LieModule ℂ (lieAlgebra G) (W i)]
    (hfin : ∀ i (w : W i), ∃ N : LieSubmodule ℂ (lieAlgebra G) (W i), w ∈ N ∧ Module.Finite ℂ N)
    (hW : ∀ i, ⨆ l ∈ characterLattice G T, LieModule.weightSpace (W i) l = ⊤) :
    (∀ v : ⨁ i, W i, ∃ N : LieSubmodule ℂ (lieAlgebra G) (⨁ i, W i), v ∈ N ∧ Module.Finite ℂ N) ∧
      ⨆ l ∈ characterLattice G T, LieModule.weightSpace (⨁ i, W i) l = ⊤ := by
  classical
  let f := lieModuleOf ℂ ι (lieAlgebra G) W
  constructor
  · intro v
    induction v using DirectSum.induction_on with
    | zero => exact ⟨⊥, zero_mem _, (inferInstance : Module.Finite ℂ (⊥ : Submodule ℂ (⨁ i, W i)))⟩
    | of i w =>
      obtain ⟨N, hw, hN⟩ := hfin i w
      exact ⟨N.map (f i), ⟨w, hw, rfl⟩,
        (inferInstance : Module.Finite ℂ (N.toSubmodule.map (f i).toLinearMap))⟩
    | add v w hv hw =>
      obtain ⟨N, hv, hN⟩ := hv
      obtain ⟨P, hw, hP⟩ := hw
      refine ⟨N ⊔ P, add_mem (le_sup_left (a := N) hv) (le_sup_right (a := N) hw), ?_⟩
      have h : Module.Finite ℂ ↥(N.toSubmodule ⊔ P.toSubmodule) := inferInstance
      rwa [← LieSubmodule.sup_toSubmodule] at h
  · refine eq_top_iff.2 fun v _ => ?_
    induction v using DirectSum.induction_on with
    | zero => exact zero_mem _
    | of i w =>
      have hle : ⨆ l ∈ characterLattice G T, LieModule.weightSpace (W i) l ≤
          (⨆ l ∈ characterLattice G T, LieModule.weightSpace (⨁ i, W i) l).comap
            ((f i).restrictLie (lieSubalgebra G T)) :=
        iSup₂_le fun l hl w hw =>
          le_iSup₂ (f := fun l (_ : l ∈ characterLattice G T) => LieModule.weightSpace (⨁ i, W i) l)
            l hl ((LieModule.mem_weightSpace l (f i w)).2 fun t => by
              refine ((f i).map_lie (t : lieAlgebra G) w).symm.trans (Eq.trans ?_ (map_smul _ _ _))
              exact congrArg (f i) ((LieModule.mem_weightSpace l w).1 hw t))
      exact hle (hW i ▸ LieSubmodule.mem_top w)
    | add v w hv hw => exact add_mem (hv trivial) (hw trivial)

/-- **The natural module of a group of matrices is a representation**: its weights for a maximal
torus are characters. -/
theorem iSup_weightSpace_matrices (hT : IsMaximalTorus G T) :
    ⨆ l ∈ characterLattice G T, LieModule.weightSpace (n → ℂ) l = ⊤ := by
  obtain ⟨⟨hcl, -, P, hP⟩, -⟩ := hT
  refine eq_top_iff.2 fun v _ => ?_
  have hv : v = ∑ a, (P : Matrix n n ℂ).mulVec v a •
      ((P⁻¹ : GL n ℂ) : Matrix n n ℂ).mulVec (Pi.single a 1) := by
    simp only [← Matrix.mulVec_smul, ← Matrix.mulVec_sum]
    rw [← pi_eq_sum_univ' ((P : Matrix n n ℂ).mulVec v), Matrix.mulVec_mulVec]
    simp
  rw [hv]
  refine sum_mem fun a _ => SMulMemClass.smul_mem _ ?_
  refine le_iSup₂ (f := fun l (_ : l ∈ characterLattice G T) => LieModule.weightSpace (n → ℂ) l)
    (torusWeight G T P a) (torusWeight_mem_characterLattice G hP hcl a)
    ((LieModule.mem_weightSpace _ _).2 fun H => ?_)
  have hd := conj_eq_diagonal (isDiag_conj_of_mem_lieAlgebra hcl hP (coe_mem_lieAlgebra H))
  change ((H : lieAlgebra G) : Matrix n n ℂ).mulVec _ = _
  have he : ((H : lieAlgebra G) : Matrix n n ℂ) * ((P⁻¹ : GL n ℂ) : Matrix n n ℂ) =
      ((P⁻¹ : GL n ℂ) : Matrix n n ℂ) * Matrix.diagonal
        (fun a => diagEntry P a ((H : lieAlgebra G) : Matrix n n ℂ)) := by
    rw [← hd]
    simp [← mul_assoc]
  rw [Matrix.mulVec_mulVec, he, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul]
  congr 1
  ext b
  by_cases h : b = a <;> simp [Matrix.mulVec_diagonal, h]

/-- The natural module of `SL₂` as an object of `Rep_q(SL₂)` at `q = 1`. -/
noncomputable abbrev natural : LusztigRep sl2 ℂ 1 :=
  isRootDatumOf_slTwo.classicalRep (Fin 2 → ℂ) exists_finite_natural iSup_weightSpace_natural

/-- In the natural module of `SL₂` the generator `E` sends the second basis vector to the first. -/
theorem natural_E_apply (x y : ℂ) :
    natural.ρ (RestrictedUq.E sl2.latticeDatum ℂ 1 0 1) ![x, y] = ![y, 0] :=
  (E_apply isRootDatumOf_slTwo _ exists_finite_natural iSup_weightSpace_natural 0 ![x, y]).trans
    (e_lie_natural x y)

/-- In the natural module of `SL₂` the generator `F` sends the first basis vector to the second. -/
theorem natural_F_apply (x y : ℂ) :
    natural.ρ (RestrictedUq.F sl2.latticeDatum ℂ 1 0 1) ![x, y] = ![0, x] :=
  (F_apply isRootDatumOf_slTwo _ exists_finite_natural iSup_weightSpace_natural 0 ![x, y]).trans
    (f_lie_natural x y)

/-- The first basis vector of the natural module of `SL₂` has degree `1` and no other. -/
theorem natural_mem_weight_iff (m : ℤ) : ![1, 0] ∈ natural.weight m ↔ m = 1 := by
  refine (mem_weight_iff isRootDatumOf_slTwo _ exists_finite_natural iSup_weightSpace_natural m
    ![1, 0]).trans ⟨fun h => ?_, fun h H => ?_⟩
  · have h1 := congrFun ((torus_lie_natural (slTwoCoroot 1) 1 0).symm.trans (h (slTwoCoroot 1))) 0
    have h2 : (1 : ℂ) = m := by
      simpa [slTwoWeight_apply, slTwoEntry_apply, coe_slTwoCoroot] using h1
    exact_mod_cast h2.symm
  · refine (torus_lie_natural H 1 0).trans ?_
    ext i
    fin_cases i <;> simp [slTwoWeight_apply, h]

/-- A line for the torus of `SL₂`. -/
def HalfLine : Type := ℂ
deriving AddCommGroup, Module ℂ

/-- The elements of the Lie algebra of the torus are diagonal. -/
theorem isDiag_lieAlgebra_slTwoTorus (H : lieAlgebra slTwoTorus) :
    (H : Matrix (Fin 2) (Fin 2) ℂ).IsDiag := by
  simpa using isDiag_conj_of_mem_lieAlgebra (P := 1) isClosed_slTwoTorus
    (fun t ht => by simpa using ht.1) H.2

/-- The Lie algebra of the torus of `SL₂` acts on the line by half the first diagonal entry. -/
noncomputable instance : LieRingModule (lieAlgebra slTwoTorus) HalfLine where
  bracket H v := ((H : Matrix (Fin 2) (Fin 2) ℂ) 0 0 / 2) • v
  add_lie H H' v := by
    change ((_ + _) / 2 : ℂ) • v = _
    rw [add_div, add_smul]
  lie_add H v w := smul_add _ v w
  leibniz_lie H H' v := by
    have h : ((⁅H, H'⁆ : lieAlgebra slTwoTorus) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 0 := by
      have h1 : (H : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := isDiag_lieAlgebra_slTwoTorus H (by decide)
      have h2 : (H' : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 :=
        isDiag_lieAlgebra_slTwoTorus H' (by decide)
      rw [LieSubalgebra.coe_bracket, Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply,
        Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, h1, h2]
      ring
    change _ = (((⁅H, H'⁆ : lieAlgebra slTwoTorus) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 / 2) • v + _
    rw [h, zero_div, zero_smul, zero_add]
    exact smul_comm _ _ v

noncomputable instance : LieModule ℂ (lieAlgebra slTwoTorus) HalfLine where
  smul_lie c H v := by
    change ((c * _) / 2 : ℂ) • v = c • _ • v
    rw [smul_smul, mul_div_assoc]
  lie_smul c H v := smul_comm _ c v

/-- **Not every module of the Lie algebra is a representation**: on a line where the torus acts by
half a character the condition fails. -/
theorem not_iSup_weightSpace_halfLine :
    ⨆ l ∈ characterLattice slTwoTorus slTwoTorus, LieModule.weightSpace HalfLine l ≠ ⊤ := by
  have hbot : ∀ l ∈ characterLattice slTwoTorus slTwoTorus,
      LieModule.weightSpace HalfLine l ≤ ⊥ := fun l hl v hv => by
    obtain ⟨k, rfl⟩ := exists_eq_sum_torusWeight slTwoTorus (P := 1)
      (fun t ht => by simpa using ht.1) isClosed_slTwoTorus hl
    let H : lieSubalgebra slTwoTorus slTwoTorus :=
      ⟨⟨!![1, 0; 0, -1], diagonal_mem_lieAlgebra_slTwoTorus 1⟩,
        diagonal_mem_lieAlgebra_slTwoTorus 1⟩
    have h : (1 / 2 : ℂ) • v = ((k 0 - k 1 : ℤ) : ℂ) • v := by
      refine ((LieModule.mem_weightSpace _ v).1 hv H).trans ?_
      congr 1
      simp [Fin.sum_univ_two, diagEntry_apply, H]
      ring
    rw [← sub_eq_zero, ← sub_smul] at h
    refine (smul_eq_zero.1 h).resolve_left fun h0 => ?_
    have h1 : ((1 : ℤ) : ℂ) = ((2 * (k 0 - k 1) : ℤ) : ℂ) := by
      push_cast at h0 ⊢
      linear_combination 2 * h0
    have h2 := Int.cast_injective h1
    omega
  intro htop
  have h1 : (1 : ℂ) = 0 := (iSup₂_le hbot : _ ≤ (⊥ : LieSubmodule ℂ _ HalfLine))
    (htop ▸ LieSubmodule.mem_top (show HalfLine from (1 : ℂ)))
  exact one_ne_zero h1

/-- **The Verma module** of highest weight zero of `SL₂` has characters as weights, but it is not
locally finite-dimensional. -/
theorem exists_not_locallyFinite :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : LieRingModule (lieAlgebra slTwo) V)
      (_ : LieModule ℂ (lieAlgebra slTwo) V),
      ⨆ l ∈ characterLattice slTwo slTwoTorus, LieModule.weightSpace V l = ⊤ ∧
        ¬ ∀ v : V, ∃ N : LieSubmodule ℂ (lieAlgebra slTwo) V, v ∈ N ∧ Module.Finite ℂ N := by
  obtain ⟨_, _, hσ⟩ := exists_lieModule isRootDatumOf_slTwo (envelopingAlgebra.vermaLie ℂ)
  have hρ : ∀ x v, envelopingAlgebra.vermaRep ℂ (envelopingAlgebra.ι sl2 ℂ x) v =
      envelopingAlgebra.vermaLie ℂ x v := fun x v => by
    rw [envelopingAlgebra.vermaRep, envelopingAlgebra.lift_ι]
  refine ⟨ℕ →₀ ℂ, _, _, _, inferInstance, eq_top_iff.2 fun v _ => ?_, fun h => ?_⟩
  · induction v using Finsupp.induction_linear with
    | zero => exact zero_mem _
    | add v w hv hw => exact add_mem (hv trivial) (hw trivial)
    | single m c =>
      refine le_iSup₂ (f := fun l (_ : l ∈ characterLattice slTwo slTwoTorus) =>
        LieModule.weightSpace (ℕ →₀ ℂ) l) (slTwoWeight (-2 * m)) (range_slTwoWeight ▸ ⟨_, rfl⟩)
        ((mem_weightSpace_iff isRootDatumOf_slTwo (ℕ →₀ ℂ)
          GroupRootDatumSanity.isMaximalTorus_slTwoTorus (-2 * m) _).2 fun μ => ?_)
      rw [hσ, ← hρ, envelopingAlgebra.vermaRep_h_single]
  · obtain ⟨N, h0, hN⟩ := h (Finsupp.single 0 1)
    refine envelopingAlgebra.not_exists_finite_vermaRep ℂ ⟨N.toSubmodule, h0, hN, fun a w hw => ?_⟩
    have key : ∀ x, ∀ w ∈ N.toSubmodule,
        envelopingAlgebra.vermaRep ℂ (envelopingAlgebra.ι sl2 ℂ x) w ∈ N.toSubmodule :=
      fun x w hw => by rw [hρ, ← hσ]; exact N.lie_mem hw
    exact envelopingAlgebra.map_mem_of_generators _ N.toSubmodule (fun _ => key _) (fun _ => key _)
      (fun _ => key _) a hw

end Published5.ClassicalRepSanity
