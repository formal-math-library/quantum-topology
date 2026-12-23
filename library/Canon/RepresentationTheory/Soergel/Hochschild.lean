import Canon.RepresentationTheory.Soergel.HodgeTheory.Grading
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.AbelianImages

/-!
# The abelian category of graded bimodules

Graded bimodules over a graded ring, with the bimodule maps of degree zero, have kernels,
cokernels, a zero object (`GradedBimodule.zeroObj`) and binary direct sums
(`GradedBimodule.prodBicone`), all carried by the underlying bimodules with the induced
gradings. The functor to underlying bimodules (`GradedBimodule.toBimod`) preserves kernels and
cokernels and reflects isomorphisms, so graded bimodules form an abelian category.
-/

universe u v

open CategoryTheory Limits

namespace GradedBimodule

section Internal

variable {G : Type*} [AddCommGroup G] (A : ℤ → AddSubgroup G)

/-- A `ℤ`-indexed family of additive subgroups is an internal direct sum exactly when the
corresponding `ℤ`-submodules are independent and span. -/
theorem isInternal_iff_intSubmodule :
    DirectSum.IsInternal A ↔
      iSupIndep (fun i => (A i).toIntSubmodule) ∧ ⨆ i, (A i).toIntSubmodule = ⊤ :=
  DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top fun i => (A i).toIntSubmodule

/-- An additive map of degree zero between graded groups commutes with taking homogeneous
components. -/
theorem decompose_map {H : Type*} [AddCommGroup H] (B : ℤ → AddSubgroup H)
    [DirectSum.Decomposition A] [DirectSum.Decomposition B] (φ : G →+ H)
    (hφ : ∀ {i : ℤ} {x : G}, x ∈ A i → φ x ∈ B i) (x : G) (i : ℤ) :
    (DirectSum.decompose B (φ x) i : H) = φ (DirectSum.decompose A x i) := by
  induction x using DirectSum.Decomposition.inductionOn A with
  | zero => simp
  | @homogeneous j m =>
    obtain ⟨m, hm⟩ := m
    by_cases h : j = i
    · subst h
      rw [DirectSum.decompose_of_mem_same B (hφ hm), DirectSum.decompose_of_mem_same A hm]
    · rw [DirectSum.decompose_of_mem_ne B (hφ hm) h, DirectSum.decompose_of_mem_ne A hm h,
        map_zero]
  | add m m' hm hm' => simp [hm, hm']

/-- A subgroup that contains the homogeneous components of its elements, embedded by an
injective `ι`, is graded by the preimages of the pieces. -/
theorem isInternal_comap [DirectSum.Decomposition A] {K : Type*} [AddCommGroup K] (ι : K →+ G)
    (hι : Function.Injective ι) (hS : ∀ (x : K) (i : ℤ), ∃ y, ι y = DirectSum.decompose A (ι x) i) :
    DirectSum.IsInternal fun i => (A i).comap ι := by
  classical
  have hA := (isInternal_iff_intSubmodule A).1 (DirectSum.Decomposition.isInternal A)
  rw [isInternal_iff_intSubmodule]
  refine ⟨fun i => ?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro x hxi hx
    have hle : (⨆ j, ⨆ (_ : j ≠ i), ((A j).comap ι).toIntSubmodule) ≤
        (⨆ j, ⨆ (_ : j ≠ i), (A j).toIntSubmodule).comap ι.toIntLinearMap :=
      iSup₂_le fun j hj => fun y hy =>
        (le_iSup₂ (f := fun j (_ : j ≠ i) => (A j).toIntSubmodule) j hj) hy
    have h0 : ι x = 0 := (Submodule.disjoint_def.1 (hA.1 i)) (ι x) hxi (hle hx)
    exact hι (h0.trans (map_zero ι).symm)
  · rw [eq_top_iff]
    intro x _
    choose f hf using hS x
    have hx : x = ∑ i ∈ (DirectSum.decompose A (ι x)).support, f i := by
      apply hι
      rw [map_sum]
      simp only [hf]
      exact (DirectSum.sum_support_decompose A (ι x)).symm
    rw [hx]
    refine Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i ?_
    change ι (f i) ∈ A i
    rw [hf i]
    exact SetLike.coe_mem _

/-- A homogeneous component of an element of `⨆_{j ≠ i} Aⱼ` in degree `i` is zero. -/
theorem decompose_eq_zero_of_mem_iSup_ne [DirectSum.Decomposition A] (i : ℤ) {x : G}
    (hx : x ∈ ⨆ j, ⨆ (_ : j ≠ i), (A j).toIntSubmodule) :
    (DirectSum.decompose A x i : G) = 0 := by
  let p : G →+ G := (A i).subtype.comp
    ((DFinsupp.evalAddMonoidHom i).comp (DirectSum.decomposeAddEquiv A).toAddMonoidHom)
  have hle : (⨆ j, ⨆ (_ : j ≠ i), (A j).toIntSubmodule) ≤ p.ker.toIntSubmodule :=
    iSup₂_le fun j hj => fun y hy => by
      change (DirectSum.decompose A y i : G) = 0
      exact DirectSum.decompose_of_mem_ne A hy hj
  exact hle hx

/-- The image of a grading under a surjection whose kernel contains the homogeneous components
of its elements is a grading of the target. -/
theorem isInternal_map [DirectSum.Decomposition A] {Q : Type*} [AddCommGroup Q] (π : G →+ Q)
    (hπ : Function.Surjective π)
    (hS : ∀ (x : G) (i : ℤ), π x = 0 → π (DirectSum.decompose A x i) = 0) :
    DirectSum.IsInternal fun i => (A i).map π := by
  classical
  rw [isInternal_iff_intSubmodule]
  refine ⟨fun i => ?_, ?_⟩
  · rw [Submodule.disjoint_def]
    rintro q ⟨a, ha, rfl⟩ hq
    have hle : (⨆ j, ⨆ (_ : j ≠ i), ((A j).map π).toIntSubmodule) ≤
        (⨆ j, ⨆ (_ : j ≠ i), (A j).toIntSubmodule).map π.toIntLinearMap :=
      iSup₂_le fun j hj => by
        rintro _ ⟨y, hy, rfl⟩
        exact ⟨y, (le_iSup₂ (f := fun j (_ : j ≠ i) => (A j).toIntSubmodule) j hj) hy, rfl⟩
    obtain ⟨b, hb, hab⟩ := hle hq
    have hb0 := decompose_eq_zero_of_mem_iSup_ne A i hb
    have hker : π (a - b) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.2 hab.symm
    have h := hS (a - b) i hker
    rw [DirectSum.decompose_sub, DirectSum.sub_apply, AddSubgroup.coe_sub,
      DirectSum.decompose_of_mem_same A ha, hb0, sub_zero] at h
    exact h
  · rw [eq_top_iff]
    intro q _
    obtain ⟨x, rfl⟩ := hπ q
    rw [← DirectSum.sum_support_decompose A x, map_sum]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.mem_iSup_of_mem i (AddSubgroup.mem_map_of_mem π (SetLike.coe_mem _))

/-- The pieces `Aᵢ × Bᵢ` of two gradings form a grading of the product. -/
theorem isInternal_prod {H : Type*} [AddCommGroup H] (B : ℤ → AddSubgroup H)
    [DirectSum.Decomposition A] [DirectSum.Decomposition B] :
    DirectSum.IsInternal fun i => (A i).prod (B i) := by
  classical
  have hA := (isInternal_iff_intSubmodule A).1 (DirectSum.Decomposition.isInternal A)
  have hB := (isInternal_iff_intSubmodule B).1 (DirectSum.Decomposition.isInternal B)
  rw [isInternal_iff_intSubmodule]
  refine ⟨fun i => ?_, ?_⟩
  · rw [Submodule.disjoint_def]
    rintro ⟨g, h⟩ hgh hx
    have hle1 : (⨆ j, ⨆ (_ : j ≠ i), ((A j).prod (B j)).toIntSubmodule) ≤
        (⨆ j, ⨆ (_ : j ≠ i), (A j).toIntSubmodule).comap (LinearMap.fst ℤ G H) :=
      iSup₂_le fun j hj => fun y hy =>
        (le_iSup₂ (f := fun j (_ : j ≠ i) => (A j).toIntSubmodule) j hj)
          (AddSubgroup.mem_prod.1 hy).1
    have hle2 : (⨆ j, ⨆ (_ : j ≠ i), ((A j).prod (B j)).toIntSubmodule) ≤
        (⨆ j, ⨆ (_ : j ≠ i), (B j).toIntSubmodule).comap (LinearMap.snd ℤ G H) :=
      iSup₂_le fun j hj => fun y hy =>
        (le_iSup₂ (f := fun j (_ : j ≠ i) => (B j).toIntSubmodule) j hj)
          (AddSubgroup.mem_prod.1 hy).2
    have g0 : g = 0 :=
      (Submodule.disjoint_def.1 (hA.1 i)) g (AddSubgroup.mem_prod.1 hgh).1 (hle1 hx)
    have h0 : h = 0 :=
      (Submodule.disjoint_def.1 (hB.1 i)) h (AddSubgroup.mem_prod.1 hgh).2 (hle2 hx)
    rw [g0, h0]
    rfl
  · rw [eq_top_iff]
    rintro ⟨g, h⟩ _
    have e : (g, h) = ∑ i ∈ (DirectSum.decompose A g).support,
        ((DirectSum.decompose A g i : G), (0 : H)) + ∑ i ∈ (DirectSum.decompose B h).support,
        ((0 : G), (DirectSum.decompose B h i : H)) := by
      ext
      · simp [Prod.fst_sum, DirectSum.sum_support_decompose]
      · simp [Prod.snd_sum, DirectSum.sum_support_decompose]
    rw [e]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i ?_)
      (Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i ?_)
    · exact AddSubgroup.mem_prod.2 ⟨SetLike.coe_mem _, zero_mem _⟩
    · exact AddSubgroup.mem_prod.2 ⟨zero_mem _, SetLike.coe_mem _⟩

end Internal

section Abelian

open scoped TensorProduct

variable {k : Type*} {R : Type u} [CommRing k] [Ring R] [Algebra k R]
  {𝒜 : ℤ → Submodule k R} [GradedAlgebra 𝒜] {M N : GradedBimodule.{u, v} 𝒜}

/-- A morphism of graded bimodules commutes with taking homogeneous components (for the
decompositions chosen from the two gradings). -/
theorem hom_decompose (f : M ⟶ N) (x : M.bimod) (i : ℤ) :
    (@DirectSum.decompose ℤ _ _ _ _ _ _ N.grading N.isGrading.isInternal.chooseDecomposition
        (f.hom.hom x) i : N.bimod) =
      f.hom.hom (@DirectSum.decompose ℤ _ _ _ _ _ _ M.grading
        M.isGrading.isInternal.chooseDecomposition x i) := by
  let := M.isGrading.isInternal.chooseDecomposition
  let := N.isGrading.isInternal.chooseDecomposition
  exact decompose_map M.grading N.grading f.hom.hom.toAddMonoidHom f.map_mem x i

/-- The kernel object of `f : M ⟶ N`: the sub-bimodule `ker f` with the pieces `Mᵢ ∩ ker f`. -/
noncomputable def kerObj (f : M ⟶ N) : GradedBimodule.{u, v} 𝒜 where
  bimod := ModuleCat.of (R ⊗[k] Rᵐᵒᵖ) (LinearMap.ker f.hom.hom)
  grading i := (M.grading i).comap (LinearMap.ker f.hom.hom).subtype.toAddMonoidHom
  isGrading :=
    { isInternal := by
        let := M.isGrading.isInternal.chooseDecomposition
        refine isInternal_comap M.grading _ Subtype.val_injective fun x i => ?_
        refine ⟨⟨_, ?_⟩, rfl⟩
        rw [LinearMap.mem_ker]
        have h := hom_decompose f x.1 i
        have hx : f.hom.hom x.1 = 0 := x.2
        rw [hx, DirectSum.decompose_zero] at h
        exact h.symm
      left_mem := fun hr hm => M.isGrading.left_mem hr hm
      right_mem := fun hr hm => M.isGrading.right_mem hr hm }

/-- The inclusion of the kernel object `ker f` into `M`. -/
noncomputable def kerι (f : M ⟶ N) : kerObj f ⟶ M :=
  ⟨ModuleCat.ofHom (LinearMap.ker f.hom.hom).subtype, fun hm => hm⟩

/-- The inclusion of `ker f` followed by `f` is zero. -/
theorem kerι_comp (f : M ⟶ N) : kerι f ≫ f = 0 :=
  Hom.ext (ModuleCat.hom_ext (LinearMap.ext fun x => x.2))

/-- The inclusion of `ker f` is a kernel of `f` among graded bimodules. -/
noncomputable def kerIsLimit (f : M ⟶ N) :
    IsLimit (KernelFork.ofι (kerι f) (kerι_comp f)) :=
  KernelFork.IsLimit.ofι _ _
    (fun {W} e he => ⟨ModuleCat.ofHom (e.hom.hom.codRestrict _ (fun w =>
        congrArg (fun z : W ⟶ N => z.hom.hom w) he)), fun hw => e.map_mem hw⟩)
    (fun _ _ => rfl)
    (fun {W} _ _ _ hm => Hom.ext (ModuleCat.hom_ext (LinearMap.ext fun w =>
      Subtype.ext (congrArg (fun z : W ⟶ M => z.hom.hom w) hm))))

/-- The cokernel object of `f : M ⟶ N`: the quotient `N ⧸ range f` with the images of the
pieces `Nᵢ`. -/
noncomputable def cokerObj (f : M ⟶ N) : GradedBimodule.{u, v} 𝒜 where
  bimod := ModuleCat.of (R ⊗[k] Rᵐᵒᵖ) (N.bimod ⧸ LinearMap.range f.hom.hom)
  grading i := (N.grading i).map (LinearMap.range f.hom.hom).mkQ.toAddMonoidHom
  isGrading :=
    { isInternal := by
        let := N.isGrading.isInternal.chooseDecomposition
        refine isInternal_map N.grading _ (Submodule.mkQ_surjective _) fun x i hx => ?_
        obtain ⟨y, rfl⟩ : x ∈ LinearMap.range f.hom.hom :=
          (Submodule.Quotient.mk_eq_zero _).1 hx
        refine (Submodule.Quotient.mk_eq_zero _).2 ⟨_, (hom_decompose f y i).symm⟩
      left_mem := fun {_ _ r _} hr hm => by
        obtain ⟨n, hn, rfl⟩ := hm
        exact ⟨_, N.isGrading.left_mem hr hn,
          ((LinearMap.range f.hom.hom).mkQ.map_smul (r ⊗ₜ[k] (1 : Rᵐᵒᵖ)) n)⟩
      right_mem := fun {_ _ r _} hr hm => by
        obtain ⟨n, hn, rfl⟩ := hm
        exact ⟨_, N.isGrading.right_mem hr hn,
          ((LinearMap.range f.hom.hom).mkQ.map_smul ((1 : R) ⊗ₜ[k] MulOpposite.op r) n)⟩ }

/-- The projection of `N` onto the cokernel object `N ⧸ range f`. -/
noncomputable def cokerπ (f : M ⟶ N) : N ⟶ cokerObj f :=
  ⟨ModuleCat.ofHom (LinearMap.range f.hom.hom).mkQ, fun hn => AddSubgroup.mem_map_of_mem _ hn⟩

/-- `f` followed by the projection onto `N ⧸ range f` is zero. -/
theorem comp_cokerπ (f : M ⟶ N) : f ≫ cokerπ f = 0 :=
  Hom.ext (ModuleCat.hom_ext (LinearMap.ext fun x =>
    (Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩))

/-- The projection onto `N ⧸ range f` is a cokernel of `f` among graded bimodules. -/
noncomputable def cokerIsColimit (f : M ⟶ N) :
    IsColimit (CokernelCofork.ofπ (cokerπ f) (comp_cokerπ f)) :=
  CokernelCofork.IsColimit.ofπ _ _
    (fun {W} e he => ⟨ModuleCat.ofHom ((LinearMap.range f.hom.hom).liftQ e.hom.hom (by
        rintro _ ⟨x, rfl⟩
        exact LinearMap.mem_ker.2 (congrArg (fun z : M ⟶ W => z.hom.hom x) he))),
      fun {_ _} hm => by
        obtain ⟨n, hn, rfl⟩ := hm
        exact e.map_mem hn⟩)
    (fun _ _ => rfl)
    (fun _ _ _ hm => Hom.ext (ModuleCat.hom_ext (Submodule.linearMap_qext _
      (congrArg (fun z => z.hom.hom) hm))))

/-- Graded bimodules have kernels, carried by `ker f`. -/
scoped instance hasKernels : HasKernels (GradedBimodule.{u, v} 𝒜) :=
  ⟨fun f => ⟨⟨⟨_, kerIsLimit f⟩⟩⟩⟩

/-- Graded bimodules have cokernels, carried by `N ⧸ range f`. -/
scoped instance hasCokernels : HasCokernels (GradedBimodule.{u, v} 𝒜) :=
  ⟨fun f => ⟨⟨⟨_, cokerIsColimit f⟩⟩⟩⟩

variable (𝒜) in
/-- The zero graded bimodule: the bimodule with one element, every graded piece of which is
zero. -/
noncomputable def zeroObj : GradedBimodule.{u, v} 𝒜 where
  bimod := ModuleCat.of (R ⊗[k] Rᵐᵒᵖ) PUnit.{v + 1}
  grading _ := ⊥
  isGrading :=
    { isInternal := (isInternal_iff_intSubmodule _).2
        ⟨fun _ => Submodule.disjoint_def.2 fun x _ _ => Subsingleton.elim (α := PUnit.{v + 1}) x 0,
          eq_top_iff.2 fun x _ => by
            rw [show x = 0 from Subsingleton.elim (α := PUnit.{v + 1}) x 0]
            exact zero_mem _⟩
      left_mem := fun _ _ => (AddSubgroup.mem_bot).2 (Subsingleton.elim (α := PUnit.{v + 1}) _ _)
      right_mem := fun _ _ =>
        (AddSubgroup.mem_bot).2 (Subsingleton.elim (α := PUnit.{v + 1}) _ _) }

variable (𝒜) in
/-- The zero graded bimodule is a zero object. -/
theorem isZero_zeroObj : IsZero (zeroObj.{u, v} 𝒜) where
  unique_to Y := ⟨{ default := 0, uniq := fun f => Hom.ext (ModuleCat.hom_ext
    (LinearMap.ext fun x => by
      rw [show x = 0 from Subsingleton.elim (α := PUnit.{v + 1}) x 0, map_zero, map_zero])) }⟩
  unique_from Y := ⟨{ default := 0, uniq := fun f => Hom.ext (ModuleCat.hom_ext
    (LinearMap.ext fun _ => Subsingleton.elim (α := PUnit.{v + 1}) _ _)) }⟩

/-- Graded bimodules have a zero object. -/
scoped instance hasZeroObject : HasZeroObject (GradedBimodule.{u, v} 𝒜) :=
  (isZero_zeroObj 𝒜).hasZeroObject

/-- The direct sum `M × N` of graded bimodules, with pieces `Mᵢ × Nᵢ`. -/
noncomputable def prodObj (M N : GradedBimodule.{u, v} 𝒜) : GradedBimodule.{u, v} 𝒜 where
  bimod := ModuleCat.of (R ⊗[k] Rᵐᵒᵖ) (M.bimod × N.bimod)
  grading i := (M.grading i).prod (N.grading i)
  isGrading :=
    { isInternal := by
        letI := M.isGrading.isInternal.chooseDecomposition
        letI := N.isGrading.isInternal.chooseDecomposition
        exact isInternal_prod M.grading N.grading
      left_mem := fun hr hm => AddSubgroup.mem_prod.2
        ⟨M.isGrading.left_mem hr (AddSubgroup.mem_prod.1 hm).1,
          N.isGrading.left_mem hr (AddSubgroup.mem_prod.1 hm).2⟩
      right_mem := fun hr hm => AddSubgroup.mem_prod.2
        ⟨M.isGrading.right_mem hr (AddSubgroup.mem_prod.1 hm).1,
          N.isGrading.right_mem hr (AddSubgroup.mem_prod.1 hm).2⟩ }

/-- The binary bicone on `M × N`: projections and inclusions. -/
noncomputable def prodBicone (M N : GradedBimodule.{u, v} 𝒜) : BinaryBicone M N where
  pt := prodObj M N
  fst := ⟨ModuleCat.ofHom (LinearMap.fst _ M.bimod N.bimod),
    fun hm => (AddSubgroup.mem_prod.1 hm).1⟩
  snd := ⟨ModuleCat.ofHom (LinearMap.snd _ M.bimod N.bimod),
    fun hm => (AddSubgroup.mem_prod.1 hm).2⟩
  inl := ⟨ModuleCat.ofHom (LinearMap.inl _ M.bimod N.bimod),
    fun hm => AddSubgroup.mem_prod.2 ⟨hm, zero_mem _⟩⟩
  inr := ⟨ModuleCat.ofHom (LinearMap.inr _ M.bimod N.bimod),
    fun hm => AddSubgroup.mem_prod.2 ⟨zero_mem _, hm⟩⟩
  inl_fst := Hom.ext (ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))
  inl_snd := Hom.ext (ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))
  inr_fst := Hom.ext (ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))
  inr_snd := Hom.ext (ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))

/-- Graded bimodules have binary biproducts, carried by `M × N`. -/
scoped instance hasBinaryBiproducts : HasBinaryBiproducts (GradedBimodule.{u, v} 𝒜) :=
  ⟨fun M N => HasBinaryBiproduct.mk ⟨prodBicone M N, isBinaryBilimitOfTotal _
    (Hom.ext (ModuleCat.hom_ext (LinearMap.ext fun v => Prod.ext (add_zero v.1)
      (zero_add v.2))))⟩⟩

/-- Graded bimodules have finite products. -/
scoped instance hasFiniteProducts : HasFiniteProducts (GradedBimodule.{u, v} 𝒜) :=
  hasFiniteProducts_of_has_binary_and_terminal

variable (𝒜) in
/-- The forgetful functor from graded bimodules to bimodules: a graded bimodule goes to its
underlying `R ⊗[k] Rᵐᵒᵖ`-module and a degree-zero map to its underlying bimodule map. -/
def toBimod : GradedBimodule.{u, v} 𝒜 ⥤ ModuleCat.{v} (R ⊗[k] Rᵐᵒᵖ) where
  obj M := M.bimod
  map f := f.hom

/-- The functor to underlying bimodules sends zero maps to zero maps. -/
scoped instance toBimod_preservesZeroMorphisms : (toBimod.{u, v} 𝒜).PreservesZeroMorphisms where
  map_zero _ _ := rfl

/-- The functor to underlying bimodules preserves kernels. -/
theorem toBimod_preservesKernel (f : M ⟶ N) :
    PreservesLimit (parallelPair f 0) (toBimod 𝒜) :=
  preservesLimit_of_preserves_limit_cone (kerIsLimit f)
    ((KernelFork.isLimitMapConeEquiv _ (toBimod 𝒜)).symm
      (ModuleCat.kernelIsLimit ((toBimod 𝒜).map f)))

/-- The functor to underlying bimodules preserves cokernels. -/
theorem toBimod_preservesCokernel (f : M ⟶ N) :
    PreservesColimit (parallelPair f 0) (toBimod 𝒜) :=
  preservesColimit_of_preserves_colimit_cocone (cokerIsColimit f)
    ((CokernelCofork.isColimitMapCoconeEquiv _ (toBimod 𝒜)).symm
      (ModuleCat.cokernelIsColimit ((toBimod 𝒜).map f)))

/-- The functor to underlying bimodules reflects isomorphisms: the inverse of a bijective
degree-zero map preserves degrees. -/
theorem toBimod_reflectsIsomorphisms : (toBimod.{u, v} 𝒜).ReflectsIsomorphisms where
  reflects {M N} f hf := by
    have hb : Function.Bijective f.hom.hom :=
      ConcreteCategory.bijective_of_isIso ((toBimod 𝒜).map f)
    let E := LinearEquiv.ofBijective f.hom.hom hb
    refine ⟨⟨⟨ModuleCat.ofHom E.symm.toLinearMap, fun {i n} hn => ?_⟩,
      Hom.ext (ModuleCat.hom_ext (LinearMap.ext fun x => E.symm_apply_apply x)),
      Hom.ext (ModuleCat.hom_ext (LinearMap.ext fun y => E.apply_symm_apply y))⟩⟩
    let := M.isGrading.isInternal.chooseDecomposition
    let := N.isGrading.isInternal.chooseDecomposition
    have h1 : f.hom.hom (E.symm n) = n := E.apply_symm_apply n
    have h2 := hom_decompose f (E.symm n) i
    rw [h1, DirectSum.decompose_of_mem_same N.grading hn] at h2
    have h3 : (DirectSum.decompose M.grading (E.symm n) i : M.bimod) = E.symm n :=
      hb.1 (h2.symm.trans h1.symm)
    change E.symm n ∈ M.grading i
    rw [← h3]
    exact SetLike.coe_mem _

/-- The comparison from the coimage to the image of a map of graded bimodules is an
isomorphism, because it is one on underlying bimodules. -/
theorem isIso_coimageImageComparison (f : M ⟶ N) :
    IsIso (Abelian.coimageImageComparison f) := by
  have := fun {X Y : GradedBimodule.{u, v} 𝒜} (g : X ⟶ Y) => toBimod_preservesKernel g
  have := fun {X Y : GradedBimodule.{u, v} 𝒜} (g : X ⟶ Y) => toBimod_preservesCokernel g
  have := toBimod_reflectsIsomorphisms (𝒜 := 𝒜)
  have : IsIso ((toBimod 𝒜).map (Abelian.coimageImageComparison f)) := by
    rw [Arrow.isIso_iff_isIso_of_isIso (Abelian.PreservesCoimageImageComparison.iso
      (toBimod 𝒜) f).hom]
    infer_instance
  exact isIso_of_reflects_iso _ (toBimod 𝒜)

/-- Graded `R`-bimodules with degree-zero maps form an abelian category: kernels and cokernels
are computed on underlying bimodules, with the induced gradings, and the coimage-image
comparison is an isomorphism. -/
local instance abelian : Abelian (GradedBimodule.{u, v} 𝒜) :=
  haveI : ∀ {X Y : GradedBimodule.{u, v} 𝒜} (f : X ⟶ Y),
      IsIso (Abelian.coimageImageComparison f) := isIso_coimageImageComparison
  Abelian.ofCoimageImageComparisonIsIso

end Abelian

end GradedBimodule
