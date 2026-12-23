import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.MayerVietoris
import Canon.Other.Proofs.Lemmas.Topology.SphereDegree
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Homotopy.Contractible

/-!
# Singular homology of spheres

The sphere of dimension `m` has infinite cyclic reduced homology in degree `m` and none in other
degrees.
-/

noncomputable section

open Metric Set Module
open scoped RealInnerProductSpace

namespace Canon

/-- The reduced homology of a space with exactly two points, both isolated. -/
theorem reducedHomology_two_points {X : Type} [TopologicalSpace X] [DiscreteTopology X] {p q : X}
    (hpq : p ≠ q) (h : ∀ x, x = p ∨ x = q) :
    Nonempty (ReducedHomology X 0 ≃+ ℤ) ∧ ∀ k, Subsingleton (ReducedHomology X (k + 1)) := by
  classical
  refine ⟨?_, fun k ↦ ?_⟩
  · let P : X → SingularSimplex X 0 := fun x ↦ ContinuousMap.const _ x
    let φ : singularChains X 0 →+ ℤ := evalChain fun σ ↦ if σ (stdSimplex.vertex 0) = p then 1 else 0
    have hbd : ∀ w, φ (singularBoundary X 0 w) = 0 := DFunLike.congr_fun
      (singularChains_addHom_ext (f := φ.comp (singularBoundary X 0)) (g := 0) fun τ ↦ by
        have hc : ∀ s t, τ s = τ t := fun s t ↦ PreconnectedSpace.constant inferInstance τ.continuous
        rw [AddMonoidHom.comp_apply, singularBoundary_toChain, map_sum]
        simp only [map_zsmul, φ, evalChain_toChain, AddMonoidHom.zero_apply]
        rw [Fin.sum_univ_two]
        simp [show ∀ i : Fin 2, τ.face i (stdSimplex.vertex 0) = τ (stdSimplex.vertex 0) from
          fun i ↦ hc _ _]
        split_ifs <;> norm_num)
    have hdec : ∀ c : singularChains X 0,
        ∃ a b : ℤ, c = a • (P p).toChain + b • (P q).toChain := by
      intro c
      have hle : chainsOf (fun _ : SingularSimplex X 0 ↦ True) ≤
          AddSubgroup.zmultiples (P p).toChain ⊔ AddSubgroup.zmultiples (P q).toChain := by
        refine chainsOf_le fun σ _ ↦ ?_
        have hσ : σ = P (σ (stdSimplex.vertex 0)) :=
          ContinuousMap.ext fun t ↦ congrArg σ (Subsingleton.elim t _)
        rcases h (σ (stdSimplex.vertex 0)) with h1 | h1 <;> rw [hσ, h1]
        · exact AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples _)
        · exact AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples _)
      rw [chainsOf_true] at hle
      obtain ⟨x, hx, y, hy, hxy⟩ := AddSubgroup.mem_sup.1 (hle (AddSubgroup.mem_top c))
      obtain ⟨a, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hx
      obtain ⟨b, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hy
      exact ⟨a, b, hxy.symm⟩
    have hφp : φ (P p).toChain = 1 := by simp [φ, P]
    have hφq : φ (P q).toChain = 0 := by simp [φ, P, Ne.symm hpq]
    let F : ReducedHomology X 0 →+ ℤ :=
      QuotientAddGroup.lift _ (φ.comp (reducedCycles X 0).subtype) fun z hz ↦ by
        obtain ⟨w, hw⟩ := mem_reducedBoundaries.1 hz
        show φ z.1 = 0
        rw [← hw]
        exact hbd w
    refine ⟨AddEquiv.ofBijective F ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun a ↦ ?_⟩⟩
    · obtain ⟨z, rfl⟩ := reducedClass_surjective x
      have hz : chainAugmentation X z.1 = 0 := z.2
      replace hx : φ z.1 = 0 := hx
      obtain ⟨a, b, hab⟩ := hdec z.1
      rw [hab, map_add, map_zsmul, map_zsmul, hφp, hφq] at hx
      rw [hab, map_add, map_zsmul, map_zsmul, chainAugmentation_toChain,
        chainAugmentation_toChain] at hz
      simp only [smul_eq_mul, mul_one, mul_zero, add_zero] at hx hz
      refine reducedClass_eq_zero.2 ⟨0, ?_⟩
      rw [map_zero, hab, hx, show b = 0 by omega, zero_smul, zero_smul, add_zero]
    · refine ⟨reducedClass ⟨a • (P p).toChain + (-a) • (P q).toChain, ?_⟩, ?_⟩
      · show chainAugmentation X _ = 0
        simp
      · show φ (a • (P p).toChain + (-a) • (P q).toChain) = a
        rw [map_add, map_zsmul, map_zsmul, hφp, hφq]
        simp
  · have : Subsingleton (singularHomology (k + 1) X) :=
      ModuleCat.subsingleton_of_isZero
        (AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
          (ModuleCat.{0} ℤ) (k + 1) (ModuleCat.of ℤ ℤ) (TopCat.of X) k.succ_ne_zero)
    exact (reducedHomologyEquiv X k).injective.subsingleton

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma ne_neg_self {v : E} (hv : v ≠ 0) : v ≠ -v := fun h ↦ hv (by
  have h2 : (2 : ℝ) • v = 0 := by rw [two_smul]; nth_rewrite 2 [h]; exact add_neg_cancel v
  simpa using h2)

/-- The sphere with one point removed is contractible. -/
lemma contractibleSpace_sphere_compl {v : E} (hv : ‖v‖ = 1) :
    ContractibleSpace ↥({⟨v, by simp [hv]⟩}ᶜ : Set (sphere (0 : E) 1)) := by
  have h := (stereographic hv).toHomeomorphSourceTarget
  rw [stereographic_source, stereographic_target] at h
  exact (h.trans (Homeomorph.Set.univ _)).contractibleSpace

/-- The homotopy equivalence between a sphere without two opposite points and its equator. -/
def equatorHomotopyEquiv [FiniteDimensional ℝ E] (v : E) (hv : ‖v‖ = 1) :
    ContinuousMap.HomotopyEquiv
      ↥(({⟨v, by simp [hv]⟩}ᶜ ∩ {⟨-v, by simp [hv]⟩}ᶜ) : Set (sphere (0 : E) 1))
      (sphere (0 : (ℝ ∙ v)ᗮ) 1) :=
  have hproj : ∀ x : sphere (0 : E) 1, (x : E) ≠ v → (x : E) ≠ -v →
      (ℝ ∙ v)ᗮ.orthogonalProjectionOnto (x : E) ≠ 0 := by
    intro x hxv hxv' h
    have hmem : (x : E) ∈ (ℝ ∙ v)ᗮᗮ := Submodule.orthogonalProjectionOnto_eq_zero_iff.1 h
    rw [Submodule.orthogonal_orthogonal, Submodule.mem_span_singleton] at hmem
    obtain ⟨a, ha⟩ := hmem
    have hn := mem_sphere_zero_iff_norm.1 x.2
    rw [← ha, norm_smul, hv, mul_one, Real.norm_eq_abs] at hn
    rcases eq_or_eq_neg_of_abs_eq hn with rfl | rfl
    · exact hxv (by simpa using ha.symm)
    · exact hxv' (by simpa using ha.symm)
  have hmem : ∀ y : sphere (0 : (ℝ ∙ v)ᗮ) 1, ∀ w : sphere (0 : E) 1, (w : E) = v ∨ (w : E) = -v →
      ((y : (ℝ ∙ v)ᗮ) : E) ≠ w := by
    intro y w hw hyw
    have h0 : ⟪v, ((y : (ℝ ∙ v)ᗮ) : E)⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.1 (y : (ℝ ∙ v)ᗮ).2
    rw [hyw] at h0
    rcases hw with hw | hw <;> simp [hw, hv] at h0
  have hv0 : (ℝ ∙ v)ᗮ.orthogonalProjectionOnto v = 0 :=
    Submodule.orthogonalProjectionOnto_eq_zero_iff.2
      (Submodule.le_orthogonal_orthogonal _ (Submodule.mem_span_singleton_self v))
  { toFun := ⟨fun x ↦ unitSphereRetraction (ℝ ∙ v)ᗮ ⟨(ℝ ∙ v)ᗮ.orthogonalProjectionOnto ((x : sphere (0 : E) 1) : E),
        hproj x.1 (fun h ↦ x.2.1 (Subtype.ext h)) (fun h ↦ x.2.2 (Subtype.ext h))⟩,
      (unitSphereRetraction (ℝ ∙ v)ᗮ).continuous.comp (((ℝ ∙ v)ᗮ.orthogonalProjectionOnto.continuous.comp
        (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _)⟩
    invFun := ⟨fun y ↦ ⟨⟨((y : (ℝ ∙ v)ᗮ) : E), mem_sphere_zero_iff_norm.2 (mem_sphere_zero_iff_norm.1 y.2 :)⟩,
        fun h ↦ hmem y _ (Or.inl rfl) (congrArg Subtype.val h),
        fun h ↦ hmem y _ (Or.inr rfl) (congrArg Subtype.val h)⟩,
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _⟩
    left_inv := by
      have hne : ∀ (t : unitInterval)
          (x : ↥(({⟨v, by simp [hv]⟩}ᶜ ∩ {⟨-v, by simp [hv]⟩}ᶜ) : Set (sphere (0 : E) 1))),
          (ℝ ∙ v)ᗮ.orthogonalProjectionOnto ((1 - (t : ℝ)) • ((ℝ ∙ v)ᗮ.orthogonalProjectionOnto
            ((x : sphere (0 : E) 1) : E) : E) + (t : ℝ) • ((x : sphere (0 : E) 1) : E)) ≠ 0 := by
        intro t x
        simp only [map_add, map_smul, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
        rw [← add_smul, sub_add_cancel, one_smul]
        exact hproj x.1 (fun h ↦ x.2.1 (Subtype.ext h)) (fun h ↦ x.2.2 (Subtype.ext h))
      have hne' : ∀ (t : unitInterval)
          (x : ↥(({⟨v, by simp [hv]⟩}ᶜ ∩ {⟨-v, by simp [hv]⟩}ᶜ) : Set (sphere (0 : E) 1))),
          ((1 - (t : ℝ)) • ((ℝ ∙ v)ᗮ.orthogonalProjectionOnto ((x : sphere (0 : E) 1) : E) : E) +
            (t : ℝ) • ((x : sphere (0 : E) 1) : E)) ≠ 0 := fun t x h ↦ hne t x (by rw [h, map_zero])
      refine ⟨{
        toFun := fun p ↦ ⟨unitSphereRetraction E ⟨_, hne' p.1 p.2⟩, ?_, ?_⟩
        continuous_toFun := ((unitSphereRetraction E).continuous.comp
          (Continuous.subtype_mk (((continuous_const.sub
            (continuous_subtype_val.comp continuous_fst)).smul
              (continuous_subtype_val.comp ((ℝ ∙ v)ᗮ.orthogonalProjectionOnto.continuous.comp
                (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))))).add
            ((continuous_subtype_val.comp continuous_fst).smul
              (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))) _)).subtype_mk _
        map_zero_left := fun x ↦ ?_
        map_one_left := fun x ↦ ?_ }⟩
      · intro h
        refine hne p.1 p.2 ?_
        have h2 := congrArg (fun w : sphere (0 : E) 1 ↦ (ℝ ∙ v)ᗮ.orthogonalProjectionOnto (w : E)) h
        simp only [coe_unitSphereRetraction, map_smul,
          hv0, smul_eq_zero, inv_eq_zero, norm_eq_zero] at h2
        exact h2.resolve_left (hne' p.1 p.2)
      · intro h
        refine hne p.1 p.2 ?_
        have h2 := congrArg (fun w : sphere (0 : E) 1 ↦ (ℝ ∙ v)ᗮ.orthogonalProjectionOnto (w : E)) h
        simp only [coe_unitSphereRetraction, map_smul, map_neg, neg_zero,
          hv0, smul_eq_zero, inv_eq_zero, norm_eq_zero] at h2
        exact h2.resolve_left (hne' p.1 p.2)
      · refine Subtype.ext (Subtype.ext ?_)
        simp [coe_unitSphereRetraction]
      · refine Subtype.ext (Subtype.ext ?_)
        simp [coe_unitSphereRetraction]
    right_inv := by
      refine ⟨ContinuousMap.Homotopy.cast (ContinuousMap.Homotopy.refl _) rfl
        (ContinuousMap.ext fun y ↦ Subtype.ext ?_)⟩
      simp [coe_unitSphereRetraction] }

/-- The reduced homology of the `m`-sphere is `ℤ` in degree `m` and zero elsewhere. -/
theorem reducedHomology_sphere : ∀ (m : ℕ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E], finrank ℝ E = m + 1 →
    Nonempty (ReducedHomology (sphere (0 : E) 1) m ≃+ ℤ) ∧
      ∀ k, k ≠ m → Subsingleton (ReducedHomology (sphere (0 : E) 1) k) := by
  intro m
  induction m with
  | zero =>
    intro E _ _ _ hE
    have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    obtain ⟨v, hv⟩ := NormedSpace.sphere_nonempty (x := (0 : E)).2 zero_le_one
    have hv1 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.1 hv
    have hv0 : v ≠ 0 := ne_of_mem_sphere hv one_ne_zero
    have hall : ∀ x : sphere (0 : E) 1, x = ⟨v, hv⟩ ∨ x = ⟨-v, by simp [hv1]⟩ := by
      intro x
      obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' v hv0).1 hE x
      have hn := mem_sphere_zero_iff_norm.1 x.2
      rw [← ha, norm_smul, hv1, mul_one, Real.norm_eq_abs] at hn
      rcases eq_or_eq_neg_of_abs_eq hn with rfl | rfl
      · exact Or.inl (Subtype.ext (by simpa using ha.symm))
      · exact Or.inr (Subtype.ext (by simpa using ha.symm))
    have : Finite (sphere (0 : E) 1) :=
      Finite.of_surjective (fun b : Bool ↦ if b then (⟨v, hv⟩ : sphere (0 : E) 1) else ⟨-v, by simp [hv1]⟩)
        fun x ↦ (hall x).elim (fun h ↦ ⟨true, h.symm⟩) fun h ↦ ⟨false, h.symm⟩
    obtain ⟨h1, h2⟩ := reducedHomology_two_points (X := sphere (0 : E) 1)
      (fun h ↦ ne_neg_self hv0 (congrArg Subtype.val h)) hall
    refine ⟨h1, fun k hk ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    exact h2 k
  | succ m ih =>
    intro E _ _ _ hE
    have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    obtain ⟨v, hv⟩ := NormedSpace.sphere_nonempty (x := (0 : E)).2 zero_le_one
    have hv1 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.1 hv
    have hv0 : v ≠ 0 := ne_of_mem_sphere hv one_ne_zero
    set U : Set (sphere (0 : E) 1) := {⟨v, by simp [hv1]⟩}ᶜ
    set V : Set (sphere (0 : E) 1) := {⟨-v, by simp [hv1]⟩}ᶜ
    have hU : IsOpen U := isOpen_compl_singleton
    have hV : IsOpen V := isOpen_compl_singleton
    have hcover : U ∪ V = Set.univ := by
      refine Set.eq_univ_of_forall fun x ↦ ?_
      simp only [U, V, Set.mem_union, Set.mem_compl_iff, Set.mem_singleton_iff, ← not_and_or]
      rintro ⟨h1, h2⟩
      exact ne_neg_self hv0 (congrArg Subtype.val (h1.symm.trans h2))
    have : ContractibleSpace U := contractibleSpace_sphere_compl hv1
    have : ContractibleSpace V := contractibleSpace_sphere_compl (v := -v) (by simp [hv1])
    have hs : ∀ k, Subsingleton (ReducedHomology U k) ∧ Subsingleton (ReducedHomology V k) :=
      fun k ↦ ⟨subsingleton_reducedHomology_of_contractible,
        subsingleton_reducedHomology_of_contractible⟩
    have : Fact (finrank ℝ E = (m + 1) + 1) := ⟨hE⟩
    obtain ⟨⟨e⟩, hother⟩ := ih ((ℝ ∙ v)ᗮ : Submodule ℝ E) (Submodule.finrank_orthogonal_span_singleton hv0)
    let step : ∀ k, ReducedHomology (sphere (0 : E) 1) (k + 1) ≃+
        ReducedHomology (sphere (0 : ((ℝ ∙ v)ᗮ : Submodule ℝ E)) 1) k := fun k ↦
      have := (hs (k + 1)).1
      have := (hs (k + 1)).2
      have := (hs k).1
      have := (hs k).2
      (AddEquiv.ofBijective _ (connectingMap_bijective hU hV hcover (n := k))).trans
        (reducedEquivOfHomotopyEquiv (equatorHomotopyEquiv v hv1) k)
    refine ⟨⟨(step m).trans e⟩, fun k hk ↦ ?_⟩
    rcases k with _ | k
    · have : PathConnectedSpace (sphere (0 : E) 1) :=
        isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere (by
          rw [← Module.finrank_eq_rank, hE]; exact_mod_cast Nat.succ_lt_succ (Nat.succ_pos m)) 0
          zero_le_one)
      refine subsingleton_of_forall_eq 0 fun a ↦ ?_
      obtain ⟨z, rfl⟩ := reducedClass_surjective a
      let x₀ : sphere (0 : E) 1 := ⟨v, hv⟩
      refine reducedClass_eq_zero.2 ?_
      have key : ∀ c : singularChains (sphere (0 : E) 1) 0, ∃ w, singularBoundary _ 0 w =
          c - chainAugmentation _ c •
            SingularSimplex.toChain (ContinuousMap.const _ x₀ : SingularSimplex _ 0) := by
        intro c
        let pt := SingularSimplex.toChain (ContinuousMap.const _ x₀ : SingularSimplex _ 0)
        refine chainsOf_le (H := (singularBoundary (sphere (0 : E) 1) 0).range.comap
          (AddMonoidHom.id _ - (zmultiplesHom _ pt).comp (chainAugmentation _))) (fun σ _ ↦ ?_)
          (by rw [chainsOf_true]; exact AddSubgroup.mem_top c)
        obtain ⟨γ⟩ := PathConnectedSpace.joined x₀ (σ (stdSimplex.vertex 0))
        refine ⟨(pathSimplex γ.toContinuousMap).toChain, ?_⟩
        rw [singularBoundary_pathSimplex]
        simp only [AddMonoidHom.sub_apply, AddMonoidHom.id_apply, AddMonoidHom.comp_apply,
          chainAugmentation_toChain, zmultiplesHom_apply, one_zsmul, γ.source, γ.target,
          Path.coe_toContinuousMap, pt]
        congr 2
        exact ContinuousMap.ext fun t ↦ congrArg σ (Subsingleton.elim _ t)
      obtain ⟨w, hw⟩ := key z.1
      refine ⟨w, hw.trans ?_⟩
      rw [show chainAugmentation _ z.1 = 0 from z.2, zero_smul, sub_zero]
    · have := hother k fun h ↦ hk (congrArg Nat.succ h)
      exact (step k).injective.subsingleton

/-- In positive degree, the homology of the `m`-sphere vanishes outside degree `m`. -/
theorem subsingleton_singularHomology_sphere [FiniteDimensional ℝ E] {m k : ℕ}
    (hE : finrank ℝ E = m + 1) (hk : k ≠ 0) (hkm : k ≠ m) :
    Subsingleton (singularHomology k (sphere (0 : E) 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have := (reducedHomology_sphere m E hE).2 _ hkm
  exact (reducedHomologyEquiv _ k).symm.injective.subsingleton

/-- The top homology of a sphere of positive dimension is infinite cyclic. -/
theorem nonempty_singularHomology_sphere_equiv [FiniteDimensional ℝ E] {m : ℕ}
    (hE : finrank ℝ E = m + 2) : Nonempty (singularHomology (m + 1) (sphere (0 : E) 1) ≃+ ℤ) :=
  (reducedHomology_sphere (m + 1) E hE).1.map fun e ↦ (reducedHomologyEquiv _ m).symm.trans e

end Canon
