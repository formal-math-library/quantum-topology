import Canon.AlgebraicGeometry.Group.Reductive.Pinning.GL2
import Canon.RepresentationTheory.Soergel.FreeMonodromic
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.Data.Complex.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

noncomputable section

open CategoryTheory MonoidalCategory Module TensorProduct Opposite LaurentPolynomial

namespace HopfAlgebra.SplitReductiveGroup.Pinning

variable {K : Type*} [CommRing K] {H' : Type*} [CommRing H'] [HopfAlgebra K H']
  {ι' X' Y' : Type*} [Finite ι'] [AddCommGroup X'] [AddCommGroup Y'] [Module.Finite ℤ X']
  [Module.Finite ℤ Y'] {Gv : SplitReductiveGroup K H' ι' X' Y'} (pv : Gv.Pinning)

/-- A simple root `α_s` of the pinning is a root of `B^∨`. -/
theorem mem_borelRoots_of_mem_support {i : ι'} (hi : i ∈ pv.base.support) :
    i ∈ pv.borelRoots :=
  RootPairing.Base.isPos_of_mem_support hi

/-- `-α_s` is not a root of `B^∨`, so `P_s^∨ ⊋ B^∨`. -/
theorem reflectionPerm_notMem_borelRoots (s : pv.base.support) :
    Gv.rootDatum.reflectionPerm s s ∉ pv.borelRoots := fun h ↦
  letI := Gv.rootDatum.indexNeg
  (RootPairing.Base.IsPos.neg_iff_not pv.base s).mp h
    (RootPairing.Base.isPos_of_mem_support s.2)

/-- `-α_s` is a root of `P_s^∨`. -/
theorem reflectionPerm_mem_parabolicRoots (s : pv.base.support) :
    Gv.rootDatum.reflectionPerm s s ∈ pv.parabolicRoots s :=
  Set.mem_insert _ _

/-- `B^∨ ⊆ P_s^∨`. -/
theorem borelRoots_subset_parabolicRoots (s : pv.base.support) :
    pv.borelRoots ⊆ pv.parabolicRoots s :=
  Set.subset_insert _ _

/-- With no roots (`G^∨ = T^∨` a split torus), `B^∨ = T^∨` has no roots. -/
theorem borelRoots_eq_empty [IsEmpty ι'] : pv.borelRoots = ∅ :=
  Set.eq_empty_of_isEmpty _

/-- `B^∨` dual to `B` has as many simple roots as `B`: `e` restricts to a bijection between the
simple roots of `pv` and the simple coroots of `b`. -/
theorem IsDualBorel.card_support {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {e : RootPairing.Equiv Gv.rootDatum P.flip} {b : P.Base}
    (h : pv.IsDualBorel e b) : pv.base.support.card = b.support.card :=
  Finset.card_nbij' e.indexEquiv e.indexEquiv.symm (fun i hi ↦ (h i).mp hi)
    (fun j hj ↦ (h _).mpr (by rwa [Equiv.apply_symm_apply]))
    (fun i _ ↦ e.indexEquiv.symm_apply_apply i) (fun j _ ↦ e.indexEquiv.apply_symm_apply j)

end HopfAlgebra.SplitReductiveGroup.Pinning

/-- A model of `D^b(B^∨\G^∨/B^∨, k)` by invariants: (lowest cohomological degree, total
dimension). Convolution adds lowest degrees and multiplies dimensions (Künneth). -/
abbrev DimModel : Type := Discrete (Multiplicative ℤ × ℕ)

/-- The shift `[n]` of the model: lowest degree `d ↦ d - n`. -/
def DimModel.shift (n : ℤ) : DimModel ⥤ DimModel where
  obj X := ⟨(Multiplicative.ofAdd (-n) * X.as.1, X.as.2)⟩
  map f := Discrete.eqToHom (congrArg (fun y ↦ (Multiplicative.ofAdd (-n) * y.1, y.2))
    (Discrete.eq_of_hom f))

/-- The `ℤ`-shift of the model. -/
instance : HasShift DimModel ℤ :=
  hasShiftMk DimModel ℤ
    { F := DimModel.shift
      zero := Discrete.natIso fun X ↦ Discrete.eqToIso
        (show (Multiplicative.ofAdd (-0 : ℤ) * X.as.1, X.as.2) = X.as by
          rw [neg_zero, ofAdd_zero, one_mul])
      add := fun n m ↦ Discrete.natIso fun X ↦ Discrete.eqToIso
        (show (Multiplicative.ofAdd (-(n + m)) * X.as.1, X.as.2) =
            (Multiplicative.ofAdd (-m) * (Multiplicative.ofAdd (-n) * X.as.1), X.as.2) by
          rw [← mul_assoc, ← ofAdd_add, neg_add, add_comm])
      assoc_hom_app := fun _ _ _ _ ↦ Subsingleton.elim _ _
      zero_add_hom_app := fun _ _ ↦ Subsingleton.elim _ _
      add_zero_hom_app := fun _ _ ↦ Subsingleton.elim _ _ }

/-- The constant sheaf on `B^∨\P_s^∨ ≃ ℙ¹`: cohomology `k` in degrees `0, 2`, so lowest degree `0`
and total dimension `2`. -/
abbrev dimP1 (_ : Fin 2) : DimModel := ⟨(1, 2)⟩

namespace CategoryTheory.MonoidalCategory

/-- `E_∅^∨` is the unit of convolution. -/
theorem bottSamelsonComplex_nil : bottSamelsonComplex dimP1 [] = 𝟙_ DimModel := rfl

/-- `E_s^∨ = k_{B^∨\P_s^∨}[1]` is perverse: cohomology in degrees `-1, 1` (lowest `-1`, dim `2`). -/
theorem bottSamelsonComplex_single (s : Fin 2) :
    (bottSamelsonComplex dimP1 [s]).as = (Multiplicative.ofAdd (-1), 2) := by
  change (Multiplicative.ofAdd (-1 : ℤ) * 1, 2) = _
  rw [mul_one]

/-- `E_{(s,t)}^∨ = E_s^∨ ⋆ E_t^∨` has lowest degree `-2` and dimension `4` (`(T⁻¹ + T)²`). -/
theorem bottSamelsonComplex_pair (s t : Fin 2) :
    (bottSamelsonComplex dimP1 [s, t]).as = (Multiplicative.ofAdd (-2), 4) := by
  change ((Multiplicative.ofAdd (-1 : ℤ) * 1, 2) * (Multiplicative.ofAdd (-1 : ℤ) * 1, 2) :
    Multiplicative ℤ × ℕ) = _
  simp only [mul_one, Prod.mk_mul_mk, ← ofAdd_add]
  norm_num

end CategoryTheory.MonoidalCategory

namespace CoxeterMatrix.Realization

variable {B : Type*} {M : CoxeterMatrix B} {k : Type*} {h : Type*} [CommRing k]
  [AddCommGroup h] [Module k h] [Module.Free k h] [Module.Finite k h] (P : M.Realization k h)
  {W : Type*} [Group W] (cs : CoxeterSystem M W)

local notation "𝓡" => SymmetricAlgebra k (Dual k h)

/-- `m_w(1 ⊗ ⋯ ⊗ f ⊗ ⋯ ⊗ 1) = f`: `m_w` is multiplication of the tensor factors. -/
theorem bottSamelsonMul_single (w : List B) (i : Fin (w.length + 1)) (f : 𝓡) :
    P.bottSamelsonMul cs w (P.bottSamelsonSingle cs w i f) = f := by
  simp only [bottSamelsonMul, bottSamelsonSingle]
  erw [Ideal.Quotient.lift_mk]
  simp only [AlgHom.toRingHom_eq_coe, PiTensorProduct.singleAlgHom_apply,
      MonoidHom.mulSingle_apply, RingHom.coe_coe, PiTensorProduct.liftAlgHom_apply,
      PiTensorProduct.lift.tprod, MultilinearMap.mkPiAlgebra_apply, Finset.prod_pi_mulSingle',
      Finset.mem_univ, ↓reduceIte]

/-- `m_w` is a bimodule map: `m_w((x ⊗ y) · b) = x · m_w(b) · y`. -/
theorem bottSamelsonMul_smul (w : List B) (x y : 𝓡) (b : P.BottSamelson cs w) :
    P.bottSamelsonMul cs w ((x ⊗ₜ[k] y) • b) = x * P.bottSamelsonMul cs w b * y := by
  have hsmul : (x ⊗ₜ[k] y) • b =
      P.bottSamelsonSingle cs w 0 x * P.bottSamelsonSingle cs w (Fin.last _) y * b := by
    refine (RingHom.toModule_smul _ _ b).trans ?_
    rfl
  rw [hsmul, map_mul, map_mul, bottSamelsonMul_single, bottSamelsonMul_single, mul_right_comm]

lemma coxeter_ne_zero_self (s : B) : M s s ≠ 0 := by
  rw [M.diagonal s]
  exact one_ne_zero

/-- `j_{s,s} = id` (`m_ss = 1`, `ŝ = t̂ = (s)`), for any grading of `B_s`. -/
theorem isTopDegreeNormalized_id (s : B) (𝒜 : ℤ → Submodule k 𝓡) [GradedAlgebra 𝒜]
    (g : ℤ → AddSubgroup (P.bottSamelsonBimod cs
      (CoxeterSystem.alternatingWord s s (M s s)).reverse))
    (hg : Bimodule.IsGrading 𝒜 _ g) :
    P.IsTopDegreeNormalized cs s s (coxeter_ne_zero_self s) 𝒜 g g hg hg LinearMap.id :=
  ⟨fun _ _ hb ↦ hb, fun _ ↦ rfl⟩

/-- The zero map is not `j_{s,s}` (over a nonzero ring). -/
theorem not_isTopDegreeNormalized_zero [Nontrivial k] (s : B) (𝒜 : ℤ → Submodule k 𝓡)
    [GradedAlgebra 𝒜]
    (g : ℤ → AddSubgroup (P.bottSamelsonBimod cs
      (CoxeterSystem.alternatingWord s s (M s s)).reverse))
    (hg : Bimodule.IsGrading 𝒜 _ g) :
    ¬ P.IsTopDegreeNormalized cs s s (coxeter_ne_zero_self s) 𝒜 g g hg hg 0 := by
  intro hj
  have := hj.2 1
  simp only [LinearMap.zero_apply, map_zero, map_one, zero_ne_one] at this

/-- `j_{s,s}` is only determined modulo `R_{>0}` in degree `0`: `id + (x ⊗ 1) · id` with `x` of
degree `0` and `ε(x) = 0` is again normalised (the condition is `(m ∘ j) ⊗_R k = m ⊗_R k`, not
`m ∘ j = m`). -/
theorem isTopDegreeNormalized_id_add_smul (s : B) (𝒜 : ℤ → Submodule k 𝓡) [GradedAlgebra 𝒜]
    (g : ℤ → AddSubgroup (P.bottSamelsonBimod cs
      (CoxeterSystem.alternatingWord s s (M s s)).reverse))
    (hg : Bimodule.IsGrading 𝒜 _ g) {x : 𝓡} (hx0 : x ∈ 𝒜 0)
    (hx : SymmetricAlgebra.algebraMapInv x = 0) :
    P.IsTopDegreeNormalized cs s s (coxeter_ne_zero_self s) 𝒜 g g hg hg
      (LinearMap.id + (x ⊗ₜ[k] (1 : 𝓡)) • LinearMap.id) := by
  refine ⟨fun i b hb ↦ (g i).add_mem hb ?_, fun b ↦ ?_⟩
  · have h := hg.left_mem hx0 hb
    rw [zero_add] at h
    exact h
  · rw [LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply, LinearMap.id_apply,
      map_add, bottSamelsonMul_smul, mul_one, map_add, map_mul, hx, zero_mul, add_zero]

/-- Non-instance: `id + (x ⊗ 1) · id` with `x` homogeneous of nonzero degree is not `j_{s,s}`
(it is not of degree `0`), although `ε(m(x b)) = ε(x) ε(m b)` vanishes when `ε(x) = 0`: the
grading excludes the maps into `R_{>0} B_t̂` that the ungraded condition admits. -/
theorem not_isTopDegreeNormalized_id_add_smul (s : B) (𝒜 : ℤ → Submodule k 𝓡)
    [GradedAlgebra 𝒜]
    (g : ℤ → AddSubgroup (P.bottSamelsonBimod cs
      (CoxeterSystem.alternatingWord s s (M s s)).reverse))
    (hg : Bimodule.IsGrading 𝒜 _ g) {d : ℤ} (hd : d ≠ 0) {x : 𝓡} (hx : x ∈ 𝒜 d) {i : ℤ}
    {b : P.BottSamelson cs (CoxeterSystem.alternatingWord s s (M s s)).reverse} (hb : b ∈ g i)
    (hxb : (x ⊗ₜ[k] (1 : 𝓡)) • b ≠ 0) :
    ¬ P.IsTopDegreeNormalized cs s s (coxeter_ne_zero_self s) 𝒜 g g hg hg
      (LinearMap.id + (x ⊗ₜ[k] (1 : 𝓡)) • LinearMap.id) := by
  intro hj
  have h1 : (x ⊗ₜ[k] (1 : 𝓡)) • b ∈ g i := (add_mem_cancel_left hb).mp (hj.1 i b hb)
  have h2 : (x ⊗ₜ[k] (1 : 𝓡)) • b ∈ g (d + i) := hg.left_mem hx hb
  have hdis : Disjoint (g i) (g (d + i)) :=
    hg.isInternal.addSubgroup_iSupIndep.pairwiseDisjoint (fun h ↦ hd (by omega))
  exact hxb ((AddSubgroup.disjoint_def.mp hdis) h1 h2)

/-- A degree-`0` bimodule map `j : B_ŝ → B_t̂` with `m_t̂ ∘ j = m_ŝ` is `j_{s,t}` (for every
`m_st < ∞`, in particular `m_st = 2`). -/
theorem isTopDegreeNormalized_of_comp_eq (s t : B) (hst : M s t ≠ 0) (𝒜 : ℤ → Submodule k 𝓡)
    [GradedAlgebra 𝒜]
    (gs : ℤ → AddSubgroup (P.bottSamelsonBimod cs
      (CoxeterSystem.alternatingWord t s (M s t)).reverse))
    (gt : ℤ → AddSubgroup (P.bottSamelsonBimod cs
      (CoxeterSystem.alternatingWord s t (M s t)).reverse))
    (hs : Bimodule.IsGrading 𝒜 _ gs) (ht : Bimodule.IsGrading 𝒜 _ gt)
    (j : P.BottSamelson cs (CoxeterSystem.alternatingWord t s (M s t)).reverse →ₗ[𝓡 ⊗[k] 𝓡]
      P.BottSamelson cs (CoxeterSystem.alternatingWord s t (M s t)).reverse)
    (hdeg : ∀ i b, b ∈ gs i → j b ∈ gt i)
    (hm : ∀ b, P.bottSamelsonMul cs _ (j b) = P.bottSamelsonMul cs _ b) :
    P.IsTopDegreeNormalized cs s t hst 𝒜 gs gt hs ht j :=
  ⟨hdeg, fun b ↦ by rw [hm]⟩

end CoxeterMatrix.Realization

namespace IsLocallyClosed

variable {X : Type*} [TopologicalSpace X] {s : Set X}

/-- A closed cell has empty boundary: `X ∖ ∂X_w = X`. -/
theorem coborderOpens_eq_top (hs : IsClosed s) : hs.isLocallyClosed.coborderOpens = ⊤ :=
  TopologicalSpace.Opens.ext hs.coborder_eq

/-- The cell lies in `X ∖ ∂X_w`. -/
theorem subset_coborderOpens (hs : IsLocallyClosed s) : s ⊆ hs.coborderOpens :=
  subset_coborder

/-- `X ∖ ∂X_w` misses the boundary `∂X_w = X̄_w ∖ X_w`. -/
theorem disjoint_coborderOpens (hs : IsLocallyClosed s) :
    Disjoint (closure s \ s) (hs.coborderOpens : Set X) :=
  disjoint_compl_right

/-- A dense open cell (the big cell) is its own `X ∖ ∂X_w`. -/
theorem coborderOpens_eq_of_isOpen_of_dense (ho : IsOpen s) (hd : Dense s) :
    ho.isLocallyClosed.coborderOpens = ⟨s, ho⟩ := by
  ext1
  change coborder s = s
  rw [coborder, hd.closure_eq, ← Set.compl_eq_univ_sdiff, compl_compl]

end IsLocallyClosed

namespace CategoryTheory.FreeMonodromic

variable {X : Type*} [TopologicalSpace X]
  (F : Pseudofunctor (LocallyDiscrete (TopologicalSpace.Opens X)ᵒᵖ) Cat)
  [∀ V, Preadditive (F.obj V)] (κ : ∀ V, 𝟭 (F.obj V) ⟶ 𝟭 (F.obj V))
  (H : ∀ V, ℤ → ∀ A B : F.obj V, AddSubgroup (A ⟶ B))
  (hF : ∀ {U V} (g : U ⟶ V),
    (F.map g).toFunctor.IsFreeMonodromicPullback (κ U) (κ V) (H U) (H V))

/-- For a closed cell, `D^mix_w` is the free-monodromic complexes over `F(X)`. -/
theorem cellCategory_of_isClosed {Xw : Set X} (hw : IsClosed Xw) :
    cellCategory F κ H hw.isLocallyClosed = FreeMonodromicComplex (F.obj ⟨op ⊤⟩) (κ _) (H _) :=
  congrArg (fun V ↦ FreeMonodromicComplex (F.obj ⟨op V⟩) (κ _) (H _))
    (IsLocallyClosed.coborderOpens_eq_top hw)

/-- For a dense open cell, `D^mix_w` is the free-monodromic complexes over `F(X_w)`. -/
theorem cellCategory_of_isOpen_of_dense {Xw : Set X} (ho : IsOpen Xw) (hd : Dense Xw) :
    cellCategory F κ H ho.isLocallyClosed =
      FreeMonodromicComplex (F.obj ⟨op ⟨Xw, ho⟩⟩) (κ _) (H _) :=
  congrArg (fun V ↦ FreeMonodromicComplex (F.obj ⟨op V⟩) (κ _) (H _))
    (IsLocallyClosed.coborderOpens_eq_of_isOpen_of_dense ho hd)

/-- For a closed cell, `q^w` is the identity (via `F.mapId`), up to `F(X ∖ ∂X_w) = F(X)`: the
terms of `q^w c` are those of `c`, compatibly with the differentials. -/
theorem restriction_of_isClosed {Xw : Set X} (hw : IsClosed Xw)
    (c : FreeMonodromicComplex (F.obj ⟨op ⊤⟩) (κ _) (H _)) :
    ∃ e : ∀ i, (eqToHom (congrArg (fun V ↦ F.obj ⟨op V⟩)
        (IsLocallyClosed.coborderOpens_eq_top hw))).toFunctor.obj
        ((restriction F κ H hw.isLocallyClosed hF c).X i) ≅ c.X i,
      ∀ i j, (eqToHom (congrArg (fun V ↦ F.obj ⟨op V⟩)
        (IsLocallyClosed.coborderOpens_eq_top hw))).toFunctor.map
        ((restriction F κ H hw.isLocallyClosed hF c).δ i j) ≫ (e j).hom =
          (e i).hom ≫ c.δ i j := by
  suffices ∀ (U : TopologicalSpace.Opens X) (hU : U = ⊤),
      ∃ e : ∀ i, (eqToHom (congrArg (fun V ↦ F.obj ⟨op V⟩) hU)).toFunctor.obj
          ((F.map (homOfLE (le_top : U ≤ ⊤)).op.toLoc).toFunctor.obj (c.X i)) ≅ c.X i,
        ∀ i j, (eqToHom (congrArg (fun V ↦ F.obj ⟨op V⟩) hU)).toFunctor.map
          ((F.map (homOfLE (le_top : U ≤ ⊤)).op.toLoc).toFunctor.map (c.δ i j)) ≫ (e j).hom =
            (e i).hom ≫ c.δ i j
    from this _ (IsLocallyClosed.coborderOpens_eq_top hw)
  rintro U rfl
  exact ⟨fun i ↦ (Cat.Hom.toNatIso (F.mapId ⟨op ⊤⟩)).app (c.X i),
    fun i j ↦ (Cat.Hom.toNatIso (F.mapId ⟨op ⊤⟩)).hom.naturality (c.δ i j)⟩

/-- Restricting `q^w c` further to an open `V ⊆ X ∖ ∂X_w` is `F`'s restriction of `c` to `V`
(via `F.mapComp`), compatibly with the differentials. -/
theorem restriction_comp {Xw : Set X} (hw : IsLocallyClosed Xw) {V : TopologicalSpace.Opens X}
    (hV : V ≤ hw.coborderOpens) (c : FreeMonodromicComplex (F.obj ⟨op ⊤⟩) (κ _) (H _)) :
    ∃ e : ∀ i, ((restriction F κ H hw hF c).map (hF (homOfLE hV).op.toLoc)).X i ≅
        (c.map (hF (homOfLE (le_top : V ≤ ⊤)).op.toLoc)).X i,
      ∀ i j, ((restriction F κ H hw hF c).map (hF (homOfLE hV).op.toLoc)).δ i j ≫ (e j).hom =
        (e i).hom ≫ (c.map (hF (homOfLE (le_top : V ≤ ⊤)).op.toLoc)).δ i j :=
  ⟨fun i ↦ ((Cat.Hom.toNatIso (F.mapComp (homOfLE (le_top : hw.coborderOpens ≤ ⊤)).op.toLoc
      (homOfLE hV).op.toLoc)).app (c.X i)).symm,
    fun i j ↦ (Cat.Hom.toNatIso (F.mapComp (homOfLE (le_top : hw.coborderOpens ≤ ⊤)).op.toLoc
      (homOfLE hV).op.toLoc)).inv.naturality (c.δ i j)⟩

end CategoryTheory.FreeMonodromic

namespace CategoryTheory.Functor

/-- The degenerate case: restriction of scalars `ℚ-Mod ⥤ ℤ-Mod` (additive), with the unit
curvature `κ = 𝟙` on both sides and ungraded `Hom`s (`H = ⊤`), where `map_κ` is `f.map 𝟙 = 𝟙` and
`map_mem` is trivial. The nondegenerate model is `FreeMonodromicSanity.restrictScalars_two_smul`. -/
theorem isFreeMonodromicPullback_restrictScalars :
    (ModuleCat.restrictScalars.{0} (algebraMap ℤ ℚ)).IsFreeMonodromicPullback (𝟙 _) (𝟙 _)
      (fun _ _ _ ↦ ⊤) (fun _ _ _ ↦ ⊤) where
  additive := inferInstance
  map_κ _ := rfl
  map_mem _ _ _ _ _ := AddSubgroup.mem_top _

/-- `q^w` of a complex keeps its support bounds. -/
theorem _root_.CategoryTheory.FreeMonodromicComplex.map_lo {A B : Type*} [Category A]
    [Preadditive A] [Category B] [Preadditive B] {f : A ⥤ B} {κA : 𝟭 A ⟶ 𝟭 A}
    {κB : 𝟭 B ⟶ 𝟭 B} {HA : ℤ → ∀ X Y : A, AddSubgroup (X ⟶ Y)}
    {HB : ℤ → ∀ X Y : B, AddSubgroup (X ⟶ Y)} (hf : f.IsFreeMonodromicPullback κA κB HA HB)
    (c : FreeMonodromicComplex A κA HA) :
    (c.map hf).lo = c.lo ∧ (c.map hf).hi = c.hi ∧ ∀ i j, (c.map hf).δ i j = f.map (c.δ i j) :=
  ⟨rfl, rfl, fun _ _ ↦ rfl⟩

end CategoryTheory.Functor

namespace FreeMonodromicSanity

/-- A nondegenerate pullback datum: restriction of scalars `ℚ-Mod ⥤ ℤ-Mod`, with the curvature
`κ = 2 • 𝟙` (neither `0` nor `𝟙`) on both sides and degree subgroups `H n = ⊤` for `n = 1`, `⊥`
otherwise (differential components only at distance `1`). -/
theorem restrictScalars_two_smul :
    (ModuleCat.restrictScalars.{0} (algebraMap ℤ ℚ)).IsFreeMonodromicPullback
      ((2 : ℤ) • 𝟙 (𝟭 (ModuleCat.{0} ℚ))) ((2 : ℤ) • 𝟙 (𝟭 (ModuleCat.{0} ℤ)))
      (fun n _ _ ↦ if n = 1 then ⊤ else ⊥) (fun n _ _ ↦ if n = 1 then ⊤ else ⊥) where
  additive := inferInstance
  map_κ X := by
    simp only [NatTrans.app_zsmul, NatTrans.id_app, Functor.map_zsmul, Functor.id_obj]
    rw [CategoryTheory.Functor.map_id]
  map_mem n X Y g hg := by
    split_ifs at hg ⊢ with hn
    · exact AddSubgroup.mem_top _
    · rw [AddSubgroup.mem_bot] at hg ⊢
      rw [hg, Functor.map_zero]

/-- A non-instance: the identity of `ℚ-Mod` does not carry the curvature `𝟙` to the curvature
`2 • 𝟙` (`map_κ` fails at `ℚ`), although it is additive and preserves `H = ⊤`. -/
theorem not_isFreeMonodromicPullback_id :
    ¬ (𝟭 (ModuleCat.{0} ℚ)).IsFreeMonodromicPullback (𝟙 _) ((2 : ℤ) • 𝟙 _)
      (fun _ _ _ ↦ ⊤) (fun _ _ _ ↦ ⊤) := by
  intro h
  have h1 := congrArg (fun φ ↦ φ.hom (1 : ℚ)) (h.map_κ (ModuleCat.of ℚ ℚ))
  simp only [Functor.id_map, NatTrans.id_app, NatTrans.app_zsmul, Functor.id_obj,
    ModuleCat.hom_id, ModuleCat.hom_zsmul, LinearMap.id_coe, id_eq, LinearMap.smul_apply] at h1
  norm_num at h1

end FreeMonodromicSanity

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (Sf : Set B)

/-- `N_y h_s = −v N_y` when `ys ∉ ᶠW`. -/
theorem antisphericalOperator_single_of_notMem {i : B} {y : cs.minRightCosetReps Sf}
    (hy : (y : W) * cs.simple i ∉ cs.minRightCosetReps Sf) :
    cs.antisphericalOperator Sf i (Finsupp.single y 1) =
      (-T 1 : ℤ[T;T⁻¹]) • Finsupp.single y 1 := by
  rw [antisphericalOperator, Finsupp.linearCombination_single, one_smul, dif_neg hy]

/-- `N_y h_s = N_{ys}` when `ys ∈ ᶠW` and `ys > y`. -/
theorem antisphericalOperator_single_of_not_isRightDescent {i : B} {y : cs.minRightCosetReps Sf}
    (hy : (y : W) * cs.simple i ∈ cs.minRightCosetReps Sf) (hd : ¬ cs.IsRightDescent y i) :
    cs.antisphericalOperator Sf i (Finsupp.single y 1) = Finsupp.single ⟨_, hy⟩ 1 := by
  rw [antisphericalOperator, Finsupp.linearCombination_single, one_smul, dif_pos hy, if_neg hd]

/-- For `Sf = S` (`W_f = W`), `ᶠW = {1}`: `ℓ(y) ≤ ℓ(y⁻¹ y) = 0` for `y ∈ ᶠW`. -/
theorem eq_antisphericalOne_of_univ (y : cs.minRightCosetReps Set.univ) :
    y = cs.antisphericalOne Set.univ := by
  have hy := y.2 (y : W)⁻¹ (by
    rw [CoxeterSystem.parabolicSubgroup, Set.image_univ, cs.subgroup_closure_range_simple]
    exact Subgroup.mem_top _)
  rw [inv_mul_cancel, cs.length_one, Nat.le_zero, cs.length_eq_zero_iff] at hy
  exact Subtype.ext hy

variable {cs Sf}

/-- `b_s = h_s + v` preserves bar-invariance: `m̄ = m` implies `(m b_s)‾ = m b_s`. -/
theorem AntisphericalBarInvolution.map_operator_add_smul (β : cs.AntisphericalBarInvolution Sf)
    (i : B) {m : cs.minRightCosetReps Sf →₀ ℤ[T;T⁻¹]} (hm : β.toAddMonoidHom m = m) :
    β.toAddMonoidHom (cs.antisphericalOperator Sf i m + (T 1 : ℤ[T;T⁻¹]) • m) =
      cs.antisphericalOperator Sf i m + (T 1 : ℤ[T;T⁻¹]) • m := by
  rw [map_add, β.map_operator', β.map_smul', hm, invert_T, add_assoc, ← add_smul,
    sub_add_cancel]

end CoxeterSystem

namespace FreeMonodromicSanity

open Matrix

/-- `ℤˣ = {1, -1}`. -/
lemma units_int_cases (u : ℤˣ) : u = 1 ∨ u = -1 := Int.units_eq_one_or u

/-- Multiplication `ℤ × ℤ → ℤ` is a perfect pairing. -/
lemma isPerfPair_mul_int : (LinearMap.mul ℤ ℤ).IsPerfPair where
  bijective_left := ⟨fun a b h => by
      simpa only [LinearMap.mul_apply_apply, mul_one] using LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring (by simp only [LinearMap.mul_apply_apply, mul_one])⟩⟩
  bijective_right := ⟨fun a b h => by
      simpa only [LinearMap.flip_mul, LinearMap.mul_apply_apply, mul_one] using
        LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring
      (by simp only [LinearMap.flip_mul, LinearMap.mul_apply_apply, mul_one])⟩⟩

/-- `u ↦ c u`, `ℤˣ ↪ ℤ`, for `c ≠ 0`. -/
def unitsScale (c : ℤ) (hc : c ≠ 0) : ℤˣ ↪ ℤ :=
  ⟨fun u => c * u, fun _ _ h => Units.ext (mul_left_cancel₀ hc h)⟩

@[simp] lemma unitsScale_apply (c : ℤ) (hc : c ≠ 0) (u : ℤˣ) : unitsScale c hc u = c * u := rfl

/-- The root datum of `PGL₂`: `X = X^∨ = ℤ`, roots `±1`, coroots `±2`. -/
def rootDatumPGL2 : RootPairing ℤˣ ℤ ℤ ℤ where
  toLinearMap := LinearMap.mul ℤ ℤ
  isPerfPair_toLinearMap := isPerfPair_mul_int
  root := unitsScale 1 one_ne_zero
  coroot := unitsScale 2 two_ne_zero
  root_coroot_two u := by rcases units_int_cases u with rfl | rfl <;> simp only [unitsScale_apply,
      Units.val_one, mul_one, LinearMap.mul_apply_apply, one_mul, Units.val_neg, Int.reduceNeg,
      mul_neg, map_neg, LinearMap.neg_apply, neg_neg]
  reflectionPerm _ := Equiv.neg ℤˣ
  reflectionPerm_root u v := by
    rcases units_int_cases u with rfl | rfl <;> rcases units_int_cases v with rfl | rfl <;>
      simp only [unitsScale_apply, Units.val_one, mul_one, LinearMap.mul_apply_apply, one_mul,
          Int.zsmul_eq_mul, Int.reduceSub, Equiv.neg_apply, Units.val_neg, Int.reduceNeg, mul_neg,
          map_neg, LinearMap.neg_apply, sub_neg_eq_add, Int.reduceAdd, neg_neg]
  reflectionPerm_coroot u v := by
    rcases units_int_cases u with rfl | rfl <;> rcases units_int_cases v with rfl | rfl <;>
      simp only [unitsScale_apply, Units.val_one, mul_one, LinearMap.mul_apply_apply, one_mul,
          Int.zsmul_eq_mul, Int.reduceMul, Int.reduceSub, Equiv.neg_apply, Units.val_neg,
          Int.reduceNeg, mul_neg, neg_mul, sub_neg_eq_add, Int.reduceAdd, neg_neg, map_neg,
          LinearMap.neg_apply]

open HopfAlgebra HopfAlgebra.SplitReductiveGroup in
/-- The empty root pairing on `(ℤ, ℤ)`: the root datum of `𝔾_m`. -/
def emptyPairing : RootPairing Empty ℤ ℤ ℤ where
  toLinearMap := LinearMap.mul ℤ ℤ
  isPerfPair_toLinearMap := isPerfPair_mul_int
  root := Function.Embedding.ofIsEmpty
  coroot := Function.Embedding.ofIsEmpty
  root_coroot_two i := i.elim
  reflectionPerm i := i.elim
  reflectionPerm_root i := i.elim
  reflectionPerm_coroot i := i.elim

/-- The empty base of the empty root pairing. -/
def emptyBase : emptyPairing.Base where
  support := ∅
  linearIndepOn_root := by simp only [Finset.coe_empty, linearIndepOn_empty]
  linearIndepOn_coroot := by simp only [Finset.coe_empty, linearIndepOn_empty]
  root_mem_or_neg_mem i := i.elim
  coroot_mem_or_neg_mem i := i.elim

/-- With no roots the big cell is the torus: `H → k[X] → k[X][x_α : α ∈ ∅]`. -/
lemma bigCellMap_nil {k H X ι : Type} [CommRing k] [CommRing H] [HopfAlgebra k H]
    [AddCommGroup X] (torus : H →ₐ[k] AddMonoidAlgebra k X) (u : ι → (H →ₐ[k] Polynomial k))
    (h : H) : HopfAlgebra.bigCellMap torus u [] [] h = MvPolynomial.C (torus h) := by
  simp only [HopfAlgebra.bigCellMap, List.map_nil, List.prod_nil, one_mul, mul_one]
  change AddMonoidAlgebra.lift k (MvPolynomial ι (AddMonoidAlgebra k X)) X
    ((MvPolynomial.C : AddMonoidAlgebra k X →+* _).toMonoidHom.comp (AddMonoidAlgebra.of k X))
    (torus h) = _
  have key : AddMonoidAlgebra.lift k (MvPolynomial ι (AddMonoidAlgebra k X)) X
      ((MvPolynomial.C : AddMonoidAlgebra k X →+* _).toMonoidHom.comp (AddMonoidAlgebra.of k X)) =
      IsScalarTower.toAlgHom k (AddMonoidAlgebra k X) (MvPolynomial ι (AddMonoidAlgebra k X)) :=
    AddMonoidAlgebra.algHom_ext (fun x => by
      rw [AddMonoidAlgebra.lift_single, one_smul, IsScalarTower.toAlgHom_apply,
        MvPolynomial.algebraMap_eq]
      rfl) (Subsingleton.elim _ _)
  rw [key, IsScalarTower.toAlgHom_apply, MvPolynomial.algebraMap_eq]

/-- The split torus `𝔾_m = Spec k[ℤ]`, split reductive with no roots. -/
def splitTorus (k : Type) [CommRing k] :
    HopfAlgebra.SplitReductiveGroup k (AddMonoidAlgebra k ℤ) Empty ℤ ℤ where
  rootDatum := emptyPairing
  torus := BialgHom.id k _
  torus_surjective x := ⟨x, rfl⟩
  exists_rootHom := ⟨fun i => i.elim, fun i => i.elim, fun i => i.elim, emptyBase, [], [],
    List.nodup_nil, List.nodup_nil, fun i => i.elim, fun i => i.elim,
    fun x y hxy => MvPolynomial.C_injective _ _
      ((bigCellMap_nil _ _ x).symm.trans (hxy.trans (bigCellMap_nil _ _ y))),
    1, by simp only [map_one, isUnit_one], fun a => by
      obtain ⟨c, rfl⟩ := MvPolynomial.C_surjective Empty a
      exact ⟨c, 0, by rw [pow_zero, mul_one, bigCellMap_nil]; rfl⟩⟩

/-- The pinning of `𝔾_m`: no simple roots, `B^∨ = T^∨`. -/
def torusPinning (k : Type) [CommRing k] : (splitTorus k).Pinning where
  base := emptyBase
  rootHom i := i.1.elim
  isRootHom i := i.1.elim

/-- The empty root datum of `𝔾_m` is its own dual (`X = Y = ℤ`, pairing `(x, y) ↦ xy`). -/
def torusEquivFlip : RootPairing.Equiv emptyPairing emptyPairing.flip where
  weightMap := LinearMap.id
  coweightMap := LinearMap.id
  indexEquiv := Equiv.refl Empty
  weight_coweight_transpose := by
    ext
    simp only [RootPairing.flip, emptyPairing, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.dualMap_apply, LinearMap.id_coe, id_eq, LinearMap.flip_flip, LinearEquiv.coe_coe,
      LinearMap.toLinearMap_toPerfPair, LinearMap.flip_apply, LinearMap.mul_apply_apply]
  root_weightMap := funext fun i => i.elim
  coroot_coweightMap := funext fun i => i.elim
  bijective_weightMap := Function.bijective_id
  bijective_coweightMap := Function.bijective_id

/-- `χ ↦ (χ(1, 0), χ(0, 1))`, `X^*(T) ≅ ℤ²` for the diagonal torus of `GL₂`. -/
def evalBasis : Module.Dual ℤ (ℤ × ℤ) →ₗ[ℤ] ℤ × ℤ where
  toFun χ := (χ (1, 0), χ (0, 1))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma evalBasis_apply (χ : Module.Dual ℤ (ℤ × ℤ)) :
    evalBasis χ = (χ (1, 0), χ (0, 1)) :=
  rfl

lemma bijective_evalBasis : Function.Bijective evalBasis := by
  refine ⟨fun χ ψ h => ?_, fun v => ⟨v.1 • LinearMap.fst ℤ ℤ ℤ + v.2 • LinearMap.snd ℤ ℤ ℤ, ?_⟩⟩
  · simp only [evalBasis_apply, Prod.mk.injEq] at h
    exact LinearMap.prod_ext (LinearMap.ext_ring h.1) (LinearMap.ext_ring h.2)
  · simp only [evalBasis_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.fst_apply,
      Int.zsmul_eq_mul, mul_one, LinearMap.snd_apply, mul_zero, add_zero, zero_add, Prod.mk.eta]

lemma dual_apply_pair (χ : Module.Dual ℤ (ℤ × ℤ)) (a b : ℤ) :
    χ (a, b) = a * χ (1, 0) + b * χ (0, 1) := by
  have : ((a, b) : ℤ × ℤ) = a • ((1 : ℤ), (0 : ℤ)) + b • ((0 : ℤ), (1 : ℤ)) := by
    simp only [Prod.smul_mk, Int.zsmul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, add_zero,
      zero_add]
  rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- The root datum of `GL₂` is isomorphic to its dual (`e₁ - e₂ ↦ (1, -1)`), index map the
identity. -/
def gl2DatumEquivFlip :
    RootPairing.Equiv ReductivePinningSanity.GL2.gl2Datum
      ReductivePinningSanity.GL2.gl2Datum.flip where
  weightMap := evalBasis
  coweightMap := evalBasis
  indexEquiv := Equiv.refl Bool
  weight_coweight_transpose := by
    ext χ ψ
    simp only [RootPairing.flip, LinearMap.coe_comp, Function.comp_apply]
    simp only [ReductivePinningSanity.GL2.gl2Datum_toLinearMap, LinearMap.flip_flip,
      LinearEquiv.coe_coe, LinearMap.toLinearMap_toPerfPair, LinearMap.id_coe, id_eq,
      LinearMap.dualMap_apply, evalBasis_apply, LinearMap.flip_apply]
    rw [dual_apply_pair χ (ψ (1, 0)) (ψ (0, 1)), dual_apply_pair ψ (χ (1, 0)) (χ (0, 1))]
    ring
  root_weightMap := by
    ext b <;> cases b <;>
    simp only [RootPairing.flip_root, Function.comp_apply, ReductivePinningSanity.GL2.gl2Datum_root,
      Bool.false_eq_true, ↓reduceIte, neg_sub, evalBasis_apply, LinearMap.sub_apply,
      LinearMap.snd_apply, LinearMap.fst_apply, zero_sub, Int.reduceNeg, sub_zero, Equiv.coe_refl,
      id_eq, ReductivePinningSanity.GL2.gl2Datum_coroot]
  coroot_coweightMap := by
    ext b <;> cases b <;>
    simp only [RootPairing.flip_coroot, Equiv.refl_symm, Function.comp_apply,
      ReductivePinningSanity.GL2.gl2Datum_root,
      Bool.false_eq_true, ↓reduceIte, neg_sub, evalBasis_apply, LinearMap.sub_apply,
      LinearMap.snd_apply, LinearMap.fst_apply, zero_sub, Int.reduceNeg, sub_zero, Equiv.coe_refl,
      id_eq, ReductivePinningSanity.GL2.gl2Datum_coroot]
  bijective_weightMap := bijective_evalBasis
  bijective_coweightMap := bijective_evalBasis

/-- Degenerate case (no roots): the pinned split torus `𝔾_m` is its own dual with `B^∨ = T^∨`,
`T^∨ = 𝔾_m` (`(splitTorus k).torus` the identity). -/
theorem isDualBorel_torus (k : Type) [CommRing k] :
    (torusPinning k).IsDualBorel torusEquivFlip emptyBase :=
  fun i ↦ i.elim

/-- Degenerate case: `B^∨ = T^∨` for the split torus, no roots. -/
theorem borelRoots_torus (k : Type) [CommRing k] : (torusPinning k).borelRoots = ∅ :=
  HopfAlgebra.SplitReductiveGroup.Pinning.borelRoots_eq_empty _

variable (k : Type) [CommRing k] [IsDomain k]

/-- Test (positive case): `GL₂`'s root datum is Langlands dual to itself, so `Gv = gl2Split`
is a dual group of `GL₂` (`hdual` at `P = gl2Datum`). -/
theorem isLanglandsDual_gl2 :
    ReductivePinningSanity.GL2.gl2Datum.IsLanglandsDual
      (ReductivePinningSanity.GL2.gl2Split (k := k)).rootDatum :=
  ⟨gl2DatumEquivFlip⟩

/-- For `G = GL₂` with `B` upper triangular (base `{e₁ - e₂}`), the upper-triangular
pinning `gl2Pinning` of `G^∨ = GL₂` is the dual Borel `B^∨`. -/
theorem isDualBorel_gl2 :
    (ReductivePinningSanity.GL2.gl2Pinning (k := k)).IsDualBorel gl2DatumEquivFlip
      ReductivePinningSanity.GL2.gl2Base :=
  fun _ ↦ Iff.rfl

/-- `B^∨ ⊆ GL₂` upper triangular has the one root `e₁ - e₂` (index `true`). -/
theorem borelRoots_gl2 :
    (ReductivePinningSanity.GL2.gl2Pinning (k := k)).borelRoots = {true} :=
  Set.ext fun i ↦ ReductivePinningSanity.GL2.gl2Base_isPos_iff i

/-- `P_s^∨ = GL₂` has both roots. -/
theorem parabolicRoots_gl2 :
    (ReductivePinningSanity.GL2.gl2Pinning (k := k)).parabolicRoots
      ⟨true, Finset.mem_singleton_self true⟩ = Set.univ := by
  rw [HopfAlgebra.SplitReductiveGroup.Pinning.parabolicRoots, borelRoots_gl2]
  ext i
  cases i
  · exact iff_of_true (Set.mem_insert _ _) trivial
  · exact iff_of_true (Set.mem_insert_of_mem _ rfl) trivial

/-- The source's example, not proved (the library has no split reductive `SL₂`): the root datum of
`PGL₂` has a Langlands dual split reductive group over `ℂ` — `SL₂(ℂ)` (AMRW §3.6, the `G^∨` of
the proof of Lemma 3.10 for `G = PGL₂`) — with an identification `e` of its root datum with the
dual of that of `PGL₂` and a pinning whose Borel `B^∨` (upper triangular) is dual to a Borel of
`PGL₂` and has the simple root as its only root, while `P_s^∨` (all of `SL₂(ℂ)`) has both roots.
Stated only; no proof. -/
def ExistsSplitDualPGL2 : Prop :=
  ∃ (H' : Type) (_ : CommRing H') (_ : HopfAlgebra ℂ H')
    (Gv : HopfAlgebra.SplitReductiveGroup ℂ H' ℤˣ ℤ ℤ) (pv : Gv.Pinning)
    (e : RootPairing.Equiv Gv.rootDatum rootDatumPGL2.flip) (b : rootDatumPGL2.Base),
    pv.IsDualBorel e b ∧
      ∀ s : pv.base.support, pv.borelRoots = {(s : ℤˣ)} ∧ pv.parabolicRoots s = Set.univ

/-- `A₂`: `S = {s₀, s₁}`, `m₀₁ = 3`. -/
abbrev MA2 : CoxeterMatrix (Fin 2) := CoxeterMatrix.A 2

/-- The Coxeter group `W = S₃` of type `A₂`. -/
abbrev WA2 : Type := MA2.Group

/-- Its Coxeter system. -/
abbrev csA2 : CoxeterSystem MA2 WA2 := MA2.toCoxeterSystem

/-- The permutation representation `W → S₃`, `s₀ ↦ (0 1)`, `s₁ ↦ (1 2)`. -/
def permRep : WA2 →* Equiv.Perm (Fin 3) :=
  csA2.lift ⟨![Equiv.swap 0 1, Equiv.swap 1 2], by
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, cons_val_zero,
        Equiv.swap_mul_self, CoxeterMatrix.A, CoxeterMatrix.diagonal, one_pow, Fin.mk_one,
        cons_val_one, cons_val_fin_one, of_apply, zero_ne_one, ↓reduceIte, Fin.coe_ofNat_eq_mod,
        Nat.mod_succ, Nat.reduceAdd, Nat.zero_mod, OfNat.ofNat_ne_zero, zero_add, or_true,
        one_ne_zero, or_false] <;> decide⟩

lemma permRep_simple (i : Fin 2) :
    permRep (csA2.simple i) = ![Equiv.swap 0 1, Equiv.swap 1 2] i :=
  csA2.lift_apply_simple _ i

lemma permRep_simple' (i : Fin 2) :
    permRep (MA2.simple i) = ![Equiv.swap 0 1, Equiv.swap 1 2] i :=
  permRep_simple i

/-- An element of length `≤ 1` is `1` or simple, so one whose permutation is neither has length
at least `2`. -/
lemma two_le_length (x : WA2) (h1 : permRep x ≠ 1) (h0 : permRep x ≠ Equiv.swap 0 1)
    (h2 : permRep x ≠ Equiv.swap 1 2) : 2 ≤ csA2.length x := by
  obtain ⟨ω, hω, rfl⟩ := csA2.exists_isReduced x
  rw [hω]
  match ω with
  | [] => simp only [CoxeterSystem.wordProd_nil, map_one, ne_eq, not_true_eq_false] at h1
  | [i] =>
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, CoxeterSystem.wordProd_singleton,
        CoxeterMatrix.toCoxeterSystem_simple, permRep_simple', Nat.succ_eq_add_one, Nat.reduceAdd,
        cons_val_zero, ne_eq, not_true_eq_false] at h0
    · simp only [Fin.mk_one, Fin.isValue, CoxeterSystem.wordProd_singleton,
        CoxeterMatrix.toCoxeterSystem_simple, permRep_simple', Nat.succ_eq_add_one, Nat.reduceAdd,
        cons_val_one, cons_val_fin_one, ne_eq, not_true_eq_false] at h2
  | _ :: _ :: _ => simp only [List.length_cons, le_add_iff_nonneg_left, zero_le]

lemma mem_parabolic {u : WA2} (hu : u ∈ csA2.parabolicSubgroup {0}) :
    u = 1 ∨ u = csA2.simple 0 := by
  rw [CoxeterSystem.parabolicSubgroup, Set.image_singleton] at hu
  induction hu using Subgroup.closure_induction with
  | mem x hx => exact Or.inr hx
  | one => exact Or.inl rfl
  | mul x y _ _ hx hy =>
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact Or.inl (one_mul _)
    · exact Or.inr (one_mul _)
    · exact Or.inr (mul_one _)
    · exact Or.inl (csA2.simple_mul_simple_self 0)
  | inv x _ hx =>
    rcases hx with rfl | rfl
    · exact Or.inl inv_one
    · exact Or.inr (csA2.inv_simple 0)

lemma two_le_length_of (x : WA2) (p : Equiv.Perm (Fin 3)) (hx : permRep x = p)
    (hp : p ≠ 1 ∧ p ≠ Equiv.swap 0 1 ∧ p ≠ Equiv.swap 1 2) : 2 ≤ csA2.length x :=
  two_le_length x (hx ▸ hp.1) (hx ▸ hp.2.1) (hx ▸ hp.2.2)

/-- `ℓ(s₀s₁) = 2`. -/
lemma two_le_length_st : 2 ≤ csA2.length (csA2.simple 0 * csA2.simple 1) :=
  two_le_length_of _ (Equiv.swap 0 1 * Equiv.swap 1 2) (by simp only [Fin.isValue,
      CoxeterMatrix.toCoxeterSystem_simple, map_mul, permRep_simple', Nat.succ_eq_add_one,
      Nat.reduceAdd, cons_val_zero, cons_val_one, cons_val_fin_one]) (by decide)

/-- `ℓ(s₁s₀) = 2`. -/
lemma two_le_length_ts : 2 ≤ csA2.length (csA2.simple 1 * csA2.simple 0) :=
  two_le_length_of _ (Equiv.swap 1 2 * Equiv.swap 0 1) (by simp only [Fin.isValue,
      CoxeterMatrix.toCoxeterSystem_simple, map_mul, permRep_simple', Nat.succ_eq_add_one,
      Nat.reduceAdd, cons_val_one, cons_val_fin_one, cons_val_zero]) (by decide)

/-- `ℓ(s₀s₁s₀) ≥ 2`. -/
lemma two_le_length_sts : 2 ≤ csA2.length (csA2.simple 0 * (csA2.simple 1 * csA2.simple 0)) :=
  two_le_length_of _ (Equiv.swap 0 1 * (Equiv.swap 1 2 * Equiv.swap 0 1))
    (by simp only [Fin.isValue, CoxeterMatrix.toCoxeterSystem_simple, map_mul, permRep_simple',
        Nat.succ_eq_add_one, Nat.reduceAdd, cons_val_zero, cons_val_one,
        cons_val_fin_one]) (by decide)

/-- `s₁ ∈ ᶠW`. -/
lemma t_mem : csA2.simple 1 ∈ csA2.minRightCosetReps {0} := by
  intro u hu
  rcases mem_parabolic hu with rfl | rfl
  · simp only [Fin.isValue, CoxeterMatrix.toCoxeterSystem_simple, one_mul, Std.le_refl]
  · rw [csA2.length_simple]
    exact two_le_length_st.trans' (by norm_num)

/-- `s₁s₀ ∈ ᶠW`. -/
lemma ts_mem : csA2.simple 1 * csA2.simple 0 ∈ csA2.minRightCosetReps {0} := by
  intro u hu
  rcases mem_parabolic hu with rfl | rfl
  · simp only [Fin.isValue, CoxeterMatrix.toCoxeterSystem_simple, one_mul, Std.le_refl]
  · refine (csA2.length_mul_le _ _).trans ?_
    rw [csA2.length_simple, csA2.length_simple]
    exact two_le_length_sts

/-- `ᶠW ∋ 1`. -/
abbrev e1 : csA2.minRightCosetReps {0} := csA2.antisphericalOne {0}

/-- `ᶠW ∋ t = s₁`. -/
abbrev et : csA2.minRightCosetReps {0} := ⟨csA2.simple 1, t_mem⟩

/-- `ᶠW ∋ ts = s₁s₀`. -/
abbrev ets : csA2.minRightCosetReps {0} := ⟨csA2.simple 1 * csA2.simple 0, ts_mem⟩

lemma et_ne_e1 : et ≠ e1 := fun h => by
  have := congrArg (fun w : csA2.minRightCosetReps {0} => permRep w) h
  simp only [Fin.isValue, CoxeterMatrix.toCoxeterSystem_simple, permRep_simple',
      Nat.succ_eq_add_one, Nat.reduceAdd, cons_val_one, cons_val_fin_one,
      CoxeterSystem.antisphericalOne, map_one, Equiv.swap_eq_one_iff, Fin.reduceEq] at this

lemma ets_ne_et : ets ≠ et := fun h => by
  have := congrArg (fun w : csA2.minRightCosetReps {0} => permRep w) h
  simp only [Fin.isValue, CoxeterMatrix.toCoxeterSystem_simple, map_mul, permRep_simple',
      Nat.succ_eq_add_one, Nat.reduceAdd, cons_val_one, cons_val_fin_one, cons_val_zero,
      mul_eq_left, Equiv.swap_eq_one_iff, zero_ne_one] at this

/-- `s₀ s₀ x = x`. -/
lemma s_s (x : WA2) : csA2.simple 0 * (csA2.simple 0 * x) = x := by
  rw [← mul_assoc, csA2.simple_mul_simple_self, one_mul]

/-- `s₁ s₁ x = x`. -/
lemma t_t (x : WA2) : csA2.simple 1 * (csA2.simple 1 * x) = x := by
  rw [← mul_assoc, csA2.simple_mul_simple_self, one_mul]

/-- The braid relation `s₀ s₁ s₀ = s₁ s₀ s₁` (`m₀₁ = 3`). -/
lemma braid : csA2.simple 0 * (csA2.simple 1 * csA2.simple 0) =
    csA2.simple 1 * (csA2.simple 0 * csA2.simple 1) := by
  have h3 : (csA2.simple 0 * csA2.simple 1) ^ 3 = 1 := csA2.simple_mul_simple_pow 0 1
  have h : csA2.simple 0 * (csA2.simple 1 * csA2.simple 0) *
      (csA2.simple 1 * (csA2.simple 0 * csA2.simple 1)) = 1 := by
    rw [pow_three] at h3
    simpa only [mul_assoc] using h3
  rw [eq_inv_of_mul_eq_one_left h]
  simp only [_root_.mul_inv_rev, csA2.inv_simple, mul_assoc]

/-- `W = {1, s, t, st, ts, tst}`. -/
lemma mem_six (w : WA2) : w = 1 ∨ w = csA2.simple 0 ∨ w = csA2.simple 1 ∨
    w = csA2.simple 0 * csA2.simple 1 ∨ w = csA2.simple 1 * csA2.simple 0 ∨
    w = csA2.simple 1 * (csA2.simple 0 * csA2.simple 1) := by
  induction w using csA2.simple_induction_right with
  | one => exact Or.inl rfl
  | mul_simple_right w i ih =>
    fin_cases i <;>
    rcases ih with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Fin.zero_eta, Fin.mk_one, one_mul, mul_assoc, csA2.simple_mul_simple_self,
      mul_one, s_s, t_t, braid, true_or, or_true]

lemma s_mem_parabolic : csA2.simple 0 ∈ csA2.parabolicSubgroup {0} :=
  Subgroup.subset_closure (Set.mem_image_of_mem _ rfl)

lemma length_tst : csA2.length (csA2.simple 1 * (csA2.simple 0 * csA2.simple 1)) = 3 := by
  have h2 := two_le_length_sts
  rw [braid] at h2
  have hle := csA2.length_mul_le (csA2.simple 1) (csA2.simple 0 * csA2.simple 1)
  have hle' := csA2.length_mul_le (csA2.simple 0) (csA2.simple 1)
  have hmod := csA2.length_mul_mod_two (csA2.simple 1) (csA2.simple 0 * csA2.simple 1)
  have hmod' := csA2.length_mul_mod_two (csA2.simple 0) (csA2.simple 1)
  rw [csA2.length_simple] at hle hle' hmod hmod'
  rw [csA2.length_simple] at hle' hmod'
  omega

/-- `ᶠW = {1, t, ts}`. -/
lemma mem_fW (w : csA2.minRightCosetReps {0}) : w = e1 ∨ w = et ∨ w = ets := by
  obtain ⟨w, hw⟩ := w
  rcases mem_six w with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · have := hw _ s_mem_parabolic
    rw [csA2.simple_mul_simple_self, csA2.length_one, csA2.length_simple] at this
    omega
  · exact Or.inr (Or.inl rfl)
  · have := hw _ s_mem_parabolic
    rw [s_s, csA2.length_simple] at this
    have := two_le_length_st
    omega
  · exact Or.inr (Or.inr rfl)
  · have := hw _ s_mem_parabolic
    rw [length_tst, ← braid, s_s] at this
    have hle := csA2.length_mul_le (csA2.simple 1) (csA2.simple 0)
    rw [csA2.length_simple, csA2.length_simple] at hle
    omega

lemma ets_ne_e1 : ets ≠ e1 := fun h => by
  have := congrArg (fun w : csA2.minRightCosetReps {0} => permRep w) h
  simp only [permRep_simple', CoxeterSystem.antisphericalOne] at this
  exact absurd this (by decide)

/-- `N_1 h_t = N_t`. -/
lemma op_t_e1 : csA2.antisphericalOperator {0} 1 (Finsupp.single e1 1) = Finsupp.single et 1 := by
  have hm : ((e1 : csA2.minRightCosetReps {0}) : WA2) * csA2.simple 1 ∈
      csA2.minRightCosetReps {0} := by
    rw [show ((e1 : csA2.minRightCosetReps {0}) : WA2) = 1 from rfl, one_mul]
    exact t_mem
  rw [csA2.antisphericalOperator_single_of_not_isRightDescent {0} hm (by
    rw [CoxeterSystem.IsRightDescent, show ((e1 : csA2.minRightCosetReps {0}) : WA2) = 1 from rfl,
      one_mul, csA2.length_simple, csA2.length_one]
    omega)]
  congr 1

/-- `N_1 h_s = −v N_1` (`s ∉ ᶠW`). -/
lemma op_s_e1 : csA2.antisphericalOperator {0} 0 (Finsupp.single e1 1) =
    (-T 1 : ℤ[T;T⁻¹]) • Finsupp.single e1 1 := by
  refine csA2.antisphericalOperator_single_of_notMem {0} fun h ↦ ?_
  have := h _ s_mem_parabolic
  rw [show ((e1 : csA2.minRightCosetReps {0}) : WA2) = 1 from rfl, one_mul,
    csA2.simple_mul_simple_self, csA2.length_one, csA2.length_simple] at this
  omega

/-- `N_t h_s = N_ts`. -/
lemma op_s_et : csA2.antisphericalOperator {0} 0 (Finsupp.single et 1) = Finsupp.single ets 1 := by
  rw [csA2.antisphericalOperator_single_of_not_isRightDescent {0} ts_mem (by
    rw [CoxeterSystem.IsRightDescent, csA2.length_simple]
    have := two_le_length_ts
    change ¬ csA2.length (csA2.simple 1 * csA2.simple 0) < 1
    omega)]

/-- Every bar involution sends `N_t` to `N_t + (v − v⁻¹) N_1`. -/
theorem bar_single_et (β : csA2.AntisphericalBarInvolution {0}) :
    β.toAddMonoidHom (Finsupp.single et 1) =
      Finsupp.single et 1 + (T 1 - T (-1) : ℤ[T;T⁻¹]) • Finsupp.single e1 1 := by
  rw [← op_t_e1, β.map_operator', β.map_one']

open Classical in
/-- `N̄_y` in the standard basis: `N̄_1 = N_1`, `N̄_t = N_t + (v − v⁻¹) N_1`,
`N̄_ts = N_ts + (v − v⁻¹) N_t + (v⁻² − 1) N_1`. -/
def barBasisA2 (y : csA2.minRightCosetReps {0}) : csA2.minRightCosetReps {0} →₀ ℤ[T;T⁻¹] :=
  if y = e1 then Finsupp.single e1 1
  else if y = et then Finsupp.single et 1 + (T 1 - T (-1) : ℤ[T;T⁻¹]) • Finsupp.single e1 1
  else Finsupp.single ets 1 + (T 1 - T (-1) : ℤ[T;T⁻¹]) • Finsupp.single et 1 +
    (T (-1) * T (-1) - 1 : ℤ[T;T⁻¹]) • Finsupp.single e1 1

lemma barBasisA2_e1 : barBasisA2 e1 = Finsupp.single e1 1 := by
  rw [barBasisA2, if_pos rfl]

lemma barBasisA2_et : barBasisA2 et =
    Finsupp.single et 1 + (T 1 - T (-1) : ℤ[T;T⁻¹]) • Finsupp.single e1 1 := by
  rw [barBasisA2, if_neg et_ne_e1, if_pos rfl]

lemma barBasisA2_ets : barBasisA2 ets = Finsupp.single ets 1 +
    (T 1 - T (-1) : ℤ[T;T⁻¹]) • Finsupp.single et 1 +
    (T (-1) * T (-1) - 1 : ℤ[T;T⁻¹]) • Finsupp.single e1 1 := by
  rw [barBasisA2, if_neg ets_ne_e1, if_neg ets_ne_et]

/-- The additive map `Σ a_y N_y ↦ Σ ā_y N̄_y`. -/
def barA2Hom :
    (csA2.minRightCosetReps {0} →₀ ℤ[T;T⁻¹]) →+ (csA2.minRightCosetReps {0} →₀ ℤ[T;T⁻¹]) :=
  (Finsupp.linearCombination ℤ[T;T⁻¹] barBasisA2).toAddMonoidHom.comp
    (Finsupp.mapRange.addMonoidHom (invert : ℤ[T;T⁻¹] ≃ₐ[ℤ] ℤ[T;T⁻¹]).toAddMonoidHom)

lemma barA2Hom_smul (a : ℤ[T;T⁻¹]) (m : csA2.minRightCosetReps {0} →₀ ℤ[T;T⁻¹]) :
    barA2Hom (a • m) = invert a • barA2Hom m := by
  have : Finsupp.mapRange.addMonoidHom
      (invert : ℤ[T;T⁻¹] ≃ₐ[ℤ] ℤ[T;T⁻¹]).toAddMonoidHom (a • m) =
      invert a • Finsupp.mapRange.addMonoidHom
        (invert : ℤ[T;T⁻¹] ≃ₐ[ℤ] ℤ[T;T⁻¹]).toAddMonoidHom m := by
    ext y
    simp only [Fin.isValue, AddEquiv.toAddMonoidHom_eq_coe, Finsupp.mapRange.addMonoidHom_apply,
      AddMonoidHom.coe_coe, AddEquiv.coe_mk, AlgEquiv.toEquiv_eq_coe, EquivLike.coe_coe,
      Finsupp.mapRange_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, map_mul]
  simp only [barA2Hom, AddMonoidHom.coe_comp, Function.comp_apply, this,
    LinearMap.toAddMonoidHom_coe, map_smul]

lemma barA2Hom_single_one (y : csA2.minRightCosetReps {0}) :
    barA2Hom (Finsupp.single y 1) = barBasisA2 y := by
  simp only [Fin.isValue, barA2Hom, AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_comp,
    LinearMap.toAddMonoidHom_coe, Function.comp_apply, Finsupp.mapRange.addMonoidHom_apply,
    AddMonoidHom.coe_coe, AddEquiv.coe_mk, AlgEquiv.toEquiv_eq_coe, EquivLike.coe_coe,
    Finsupp.mapRange_single, map_one, Finsupp.linearCombination_single, one_smul]

/-- `N_t h_t = N_1 + (v⁻¹ − v) N_t`. -/
lemma op_t_et : csA2.antisphericalOperator {0} 1 (Finsupp.single et 1) =
    Finsupp.single e1 1 + (T (-1) - T 1 : ℤ[T;T⁻¹]) • Finsupp.single et 1 := by
  have he : ((et : csA2.minRightCosetReps {0}) : WA2) * csA2.simple 1 = 1 :=
    csA2.simple_mul_simple_self 1
  have hm : ((et : csA2.minRightCosetReps {0}) : WA2) * csA2.simple 1 ∈
      csA2.minRightCosetReps {0} := he ▸ (e1 : csA2.minRightCosetReps {0}).2
  have hd : csA2.IsRightDescent (et : WA2) 1 := by
    rw [CoxeterSystem.IsRightDescent, he, csA2.length_one, csA2.length_simple]
    omega
  rw [CoxeterSystem.antisphericalOperator, Finsupp.linearCombination_single, one_smul,
    dif_pos hm, if_pos hd]
  congr 2
  exact Subtype.ext he

/-- `N_ts h_s = N_t + (v⁻¹ − v) N_ts`. -/
lemma op_s_ets : csA2.antisphericalOperator {0} 0 (Finsupp.single ets 1) =
    Finsupp.single et 1 + (T (-1) - T 1 : ℤ[T;T⁻¹]) • Finsupp.single ets 1 := by
  have he : ((ets : csA2.minRightCosetReps {0}) : WA2) * csA2.simple 0 = csA2.simple 1 := by
    change csA2.simple 1 * csA2.simple 0 * csA2.simple 0 = _
    rw [mul_assoc, csA2.simple_mul_simple_self, mul_one]
  have hm : ((ets : csA2.minRightCosetReps {0}) : WA2) * csA2.simple 0 ∈
      csA2.minRightCosetReps {0} := he ▸ t_mem
  have hd : csA2.IsRightDescent (ets : WA2) 0 := by
    rw [CoxeterSystem.IsRightDescent, he, csA2.length_simple]
    exact two_le_length_ts
  rw [CoxeterSystem.antisphericalOperator, Finsupp.linearCombination_single, one_smul,
    dif_pos hm, if_pos hd]
  congr 2
  exact Subtype.ext he

/-- `N_ts h_t = −v N_ts` (`tst ∉ ᶠW`). -/
lemma op_t_ets : csA2.antisphericalOperator {0} 1 (Finsupp.single ets 1) =
    (-T 1 : ℤ[T;T⁻¹]) • Finsupp.single ets 1 := by
  refine csA2.antisphericalOperator_single_of_notMem {0} fun h ↦ ?_
  have := h _ s_mem_parabolic
  change csA2.length (csA2.simple 1 * csA2.simple 0 * csA2.simple 1) ≤
    csA2.length (csA2.simple 0 * (csA2.simple 1 * csA2.simple 0 * csA2.simple 1)) at this
  rw [mul_assoc, length_tst, ← braid, s_s] at this
  have hle := csA2.length_mul_le (csA2.simple 1) (csA2.simple 0)
  rw [csA2.length_simple, csA2.length_simple] at hle
  omega

lemma T_one_mul_T_neg_one : (T 1 * T (-1) : ℤ[T;T⁻¹]) = 1 := by
  rw [← T_add]; rfl

/-- The quadratic relation `N h_s h_s = N + (v⁻¹ − v) N h_s` of `antisphericalOperator` on the
antispherical module of `(S₃, ⟨s⟩)` (`h_s² = 1 + (v⁻¹ − v) h_s`). -/
theorem antisphericalOperator_quadratic (i : Fin 2) (m : csA2.minRightCosetReps {0} →₀ ℤ[T;T⁻¹]) :
    csA2.antisphericalOperator {0} i (csA2.antisphericalOperator {0} i m) =
      m + (T (-1) - T 1 : ℤ[T;T⁻¹]) • csA2.antisphericalOperator {0} i m := by
  induction m using Finsupp.induction_linear with
  | zero => simp only [map_zero, smul_zero, add_zero]
  | add f g hf hg => rw [map_add, map_add, hf, hg]; module
  | single y a =>
    rw [← Finsupp.smul_single_one y a, map_smul, map_smul]
    rcases mem_fW y with rfl | rfl | rfl <;> fin_cases i
    all_goals simp only [Fin.zero_eta, Fin.mk_one, op_s_e1, op_t_e1, op_s_et, op_t_et, op_s_ets,
      op_t_ets, map_add, map_smul, map_neg]
    · linear_combination (norm := module)
        (a * T_one_mul_T_neg_one) • Finsupp.single e1 (1 : ℤ[T;T⁻¹])
    · module
    · module
    · module
    · module
    · linear_combination (norm := module)
        (a * T_one_mul_T_neg_one) • Finsupp.single ets (1 : ℤ[T;T⁻¹])

/-- `(N_y h_s)‾ = N̄_y h_s + (v − v⁻¹) N̄_y` on the standard basis. -/
lemma barA2Hom_operator_single (i : Fin 2) (y : csA2.minRightCosetReps {0}) :
    barA2Hom (csA2.antisphericalOperator {0} i (Finsupp.single y 1)) =
      csA2.antisphericalOperator {0} i (barBasisA2 y) + (T 1 - T (-1) : ℤ[T;T⁻¹]) •
        barBasisA2 y := by
  rcases mem_fW y with rfl | rfl | rfl <;> fin_cases i
  all_goals simp only [Fin.zero_eta, Fin.mk_one, barBasisA2_e1, barBasisA2_et, barBasisA2_ets,
    op_s_e1, op_t_e1, op_s_et, op_t_et, op_s_ets, op_t_ets, map_add, map_smul, barA2Hom_smul,
    barA2Hom_single_one, map_sub, map_neg, invert_T, neg_neg]
  · module
  · linear_combination (norm := module) T_one_mul_T_neg_one • Finsupp.single e1 (1 : ℤ[T;T⁻¹])
  · module
  · linear_combination (norm := module)
      ((T (-1) : ℤ[T;T⁻¹]) * T_one_mul_T_neg_one) • Finsupp.single e1 (1 : ℤ[T;T⁻¹])
  · linear_combination (norm := module)
      (-T_one_mul_T_neg_one) • Finsupp.single et (1 : ℤ[T;T⁻¹]) -
      ((T (-1) : ℤ[T;T⁻¹]) * T_one_mul_T_neg_one) • Finsupp.single e1 (1 : ℤ[T;T⁻¹])

/-- The bar involution of the antispherical module `sgn ⊗_{H_f} H` of `(S₃, ⟨s⟩)` (type `A₂`,
`ᶠW = {1, t, ts}`; AMRW §7.3), the explicit `3 × 3` `(v ↦ v⁻¹)`-semilinear map
`Σ a_y N_y ↦ Σ ā_y N̄_y` with `N̄_1 = N_1`, `N̄_t = N_t + (v − v⁻¹) N_1`,
`N̄_ts = N_ts + (v − v⁻¹) N_t + (v⁻² − 1) N_1`. -/
def barInvolutionA2 : csA2.AntisphericalBarInvolution {0} where
  toAddMonoidHom := barA2Hom
  map_smul' := barA2Hom_smul
  map_one' := by rw [barA2Hom_single_one]; exact barBasisA2_e1
  map_operator' i m := by
    induction m using Finsupp.induction_linear with
    | zero => simp only [Fin.isValue, map_zero, Int.reduceNeg, smul_zero, add_zero]
    | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]; module
    | single y a =>
      rw [← Finsupp.smul_single_one y a, map_smul, barA2Hom_smul, barA2Hom_operator_single,
        barA2Hom_smul, barA2Hom_single_one, map_smul]
      module

end FreeMonodromicSanity

