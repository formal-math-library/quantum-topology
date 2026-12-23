import Canon.AlgebraicGeometry.AffineGrassmannian.IntersectionCohomology
import Canon.AlgebraicGeometry.AffineGrassmannian.IntersectionCohomology.Sanity
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Algebra.Homology.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.CategoryTheory.Monoidal.FunctorCategory

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace TopCat
open AlgebraicTopology

namespace RT.Witnesses.AlgebraicGeometry.AffineGrassmannian.IntersectionCohomology

section Singular

open Simplicial

/-- The one-point space. -/
abbrev point : TopCat.{0} := TopCat.of PUnit.{1}

/-- Every singular simplex of positive dimension of a point is degenerate. -/
instance hasDimensionLT_point : (toSSet.obj point).HasDimensionLT 1 where
  degenerate_eq_top n hn := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine Set.eq_univ_of_forall fun x => ?_
    have hs : Subsingleton ((toSSet.obj point) _⦋m + 1⦌) :=
      ⟨fun a b => (toSSetObjEquiv _ _).injective (ContinuousMap.ext fun _ => rfl)⟩
    let y := (toSSetObjEquiv point (op ⦋m⦌)).symm (ContinuousMap.const _ PUnit.unit)
    rw [Subsingleton.elim x ((toSSet.obj point).σ 0 y)]
    exact (toSSet.obj point).σ_mem_degenerate 0 y

lemma iso_hom_inv_apply (R : Type) [CommRing R] {X Y : ModuleCat.{0} R} (e : X ≅ Y) (x : X) :
    e.inv.hom (e.hom.hom x) = x := by
  rw [← ModuleCat.comp_apply, Iso.hom_inv_id, ModuleCat.id_apply]

lemma iso_inv_hom_apply (R : Type) [CommRing R] {X Y : ModuleCat.{0} R} (e : X ≅ Y) (y : Y) :
    e.hom.hom (e.inv.hom y) = y := by
  rw [← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply]

lemma stdSimplex_zero_eq (z : stdSimplex ℝ (Fin 1)) : z = stdSimplex.vertex 0 := by
  ext j
  fin_cases j
  simp [← z.2.2]

/-- The real line. -/
abbrev line : TopCat.{0} := TopCat.of ℝ

/-- The constant map `ℝ → ℝ` at `0`. -/
noncomputable def lineConst : line ⟶ line := ofHom (ContinuousMap.const ℝ 0)

/-- The straight-line contraction of `ℝ` to `0`. -/
noncomputable def lineContraction : TopCat.Homotopy (𝟙 line) lineConst where
  toFun p := (1 - (p.1 : ℝ)) * p.2
  continuous_toFun := by fun_prop
  map_zero_left x := by simp
  map_one_left x := by simp [lineConst]

/-- The normalized chain complex of `ℝ` (ℕ-graded). -/
noncomputable abbrev lineN := (toSSet.obj line).normalizedChainComplex (ModuleCat.of ℤ ℤ)

/-- The contraction as a chain homotopy `𝟙 ≃ c_*` on the normalized chains of `ℝ`. -/
noncomputable def lineNHomotopy : Homotopy (𝟙 lineN)
    (SSet.normalizedChainComplexMap (toSSet.map lineConst) (ModuleCat.of ℤ ℤ)) :=
  (Homotopy.ofEq (by
    simp only [CategoryTheory.Functor.map_id, Category.comp_id,
      SSet.fromNormalizedChainComplex_toNormalizedChainComplex])).trans
    (((lineContraction.toSSet.chainComplexMap (ModuleCat.of ℤ ℤ)).compLeft
      ((toSSet.obj line).fromNormalizedChainComplex _)).compRight
      ((toSSet.obj line).toNormalizedChainComplex _))

lemma lineConst_f_one :
    (SSet.normalizedChainComplexMap (toSSet.map lineConst) (ModuleCat.of ℤ ℤ)).f 1 = 0 := by
  have : lineConst = (ofHom (ContinuousMap.const ℝ PUnit.unit) : line ⟶ point) ≫
      ofHom (ContinuousMap.const PUnit 0) := rfl
  rw [this, toSSet.map_comp]
  change ((SSet.normalizedChainComplexFunctorObj (ModuleCat.of ℤ ℤ)).map (_ ≫ _)).f 1 = 0
  rw [Functor.map_comp, HomologicalComplex.comp_f]
  exact (congrArg (· ≫ _) (((toSSet.obj point).isZero_normalizedChainComplex_X_of_hasDimensionLT
      (ModuleCat.of ℤ ℤ) 1 1 le_rfl).eq_of_tgt _ 0)).trans zero_comp

lemma lineN_exact (c : lineN.X 1) (hc : (lineN.d 1 0).hom c = 0) :
    ∃ b, (lineN.d 2 1).hom b = c := by
  refine ⟨(lineNHomotopy.hom 1 2).hom c, ?_⟩
  have h := congrArg (fun φ => φ.hom c) (lineNHomotopy.comm 1)
  simp only [HomologicalComplex.id_f, ModuleCat.id_apply, HomologicalComplex.add_f_apply,
    lineConst_f_one] at h
  rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel 1 0 by simp),
    prevD_eq _ (show (ComplexShape.down ℕ).Rel 2 1 by simp)] at h
  simp only [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.comp_apply, hc, map_zero,
    zero_add, ModuleCat.hom_zero, LinearMap.zero_apply, add_zero] at h
  exact h.symm

/-- `H_1(ℝ; ℤ) = 0`: every `1`-cycle of `ℝ` is a boundary. -/
theorem line_cycle_boundary (c : (normalizedSingularChains ℤ line).X 1)
    (hc : ((normalizedSingularChains ℤ line).d 1 0).hom c = 0) :
    ∃ b, ((normalizedSingularChains ℤ line).d 2 1).hom b = c := by
  let e := fun n : ℕ => lineN.extendXIso ComplexShape.embeddingDownNatToInt (i := n) rfl
  have hd : ∀ (n : ℕ) x, ((normalizedSingularChains ℤ line).d ((n + 1 : ℕ) : ℤ)
      (n : ℕ)).hom x = (e n).inv.hom ((lineN.d (n + 1) n).hom ((e (n + 1)).hom.hom x)) :=
    fun n x => by
      rw [show (normalizedSingularChains ℤ line).d ((n + 1 : ℕ) : ℤ) (n : ℕ) =
        (e (n + 1)).hom ≫ lineN.d (n + 1) n ≫ (e n).inv from
        HomologicalComplex.extend_d_eq _ _ rfl rfl]
      rfl
  obtain ⟨b, hb⟩ := lineN_exact ((e 1).hom.hom c) (by
    have := congrArg (fun x => (e 0).hom.hom x) ((hd 0 c).symm.trans hc)
    simp only [iso_inv_hom_apply ℤ] at this
    exact this.trans (map_zero _))
  refine ⟨(e 2).inv.hom b, (hd 1 _).trans ?_⟩
  erw [iso_inv_hom_apply ℤ (e 2) b, hb, iso_hom_inv_apply]

/-- The affine singular `n`-simplex of `ℝ` with vertices `v`, `t ↦ Σ tᵢ vᵢ`. -/
noncomputable def aff {n : ℕ} (v : Fin (n + 1) → ℝ) : (toSSet.obj line) _⦋n⦌ :=
  (line.toSSetObjEquiv _).symm ⟨fun t => ∑ i, (t : Fin (n + 1) → ℝ) i * v i,
    continuous_finset_sum _ fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).mul continuous_const⟩

lemma aff_apply {n : ℕ} (v : Fin (n + 1) → ℝ) (t) :
    line.toSSetObjEquiv _ (aff v) t = ∑ i, (t : Fin (n + 1) → ℝ) i * v i := rfl

lemma δ_aff {n : ℕ} (v : Fin (n + 2) → ℝ) (j : Fin (n + 2)) :
    (toSSet.obj line).δ j (aff v) = aff (v ∘ j.succAbove) := by
  apply (line.toSSetObjEquiv _).injective
  ext t
  change ∑ i, (stdSimplex.map j.succAbove t : Fin (n + 2) → ℝ) i * v i = _
  rw [aff_apply]
  simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_mul,
    Function.comp_apply]
  rw [← Finset.sum_fiberwise Finset.univ j.succAbove (fun i => (t : Fin (n + 1) → ℝ) i *
    v (j.succAbove i))]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.1 hi).2]

/-- The affine path `[p, q]` takes its values in the segment from `p` to `q`. -/
lemma aff_mem_segment (p q : ℝ) (t) :
    line.toSSetObjEquiv _ (aff ![p, q]) t ∈ segment ℝ p q := by
  refine ⟨(t : Fin 2 → ℝ) 0, (t : Fin 2 → ℝ) 1, t.2.1 0, t.2.1 1, ?_, ?_⟩
  · have : ∑ i, (t : Fin 2 → ℝ) i = 1 := t.2.2
    rwa [Fin.sum_univ_two] at this
  · change _ = ∑ i, (t : Fin 2 → ℝ) i * ![p, q] i
    simp [Fin.sum_univ_two, smul_eq_mul, mul_comm]

/-- A `0`-simplex of `ℝ` is the affine simplex at its value. -/
lemma eq_aff_zero (σ : (toSSet.obj line) _⦋0⦌) :
    σ = aff ![line.toSSetObjEquiv _ σ (stdSimplex.vertex 0)] := by
  apply (line.toSSetObjEquiv _).injective
  ext t
  rw [aff_apply, stdSimplex_zero_eq t]
  simp

lemma vec_two_comp_zero (p q : ℝ) : ![p, q] ∘ (0 : Fin 2).succAbove = ![q] := by
  ext i; fin_cases i; rfl

lemma vec_two_comp_one (p q : ℝ) : ![p, q] ∘ (1 : Fin 2).succAbove = ![p] := by
  ext i; fin_cases i; rfl

lemma vec_three_comp_zero (p q r : ℝ) : ![p, q, r] ∘ (0 : Fin 3).succAbove = ![q, r] := by
  ext i; fin_cases i <;> rfl

lemma vec_three_comp_one (p q r : ℝ) : ![p, q, r] ∘ (1 : Fin 3).succAbove = ![p, r] := by
  ext i; fin_cases i <;> rfl

lemma vec_three_comp_two (p q r : ℝ) : ![p, q, r] ∘ (2 : Fin 3).succAbove = ![p, q] := by
  ext i; fin_cases i <;> rfl

/-- The map out of `C_n(X; ℤ)` sending a nondegenerate simplex `σ` to `f σ`. -/
noncomputable def chainsDesc {X : TopCat.{0}} (n : ℕ) (T : ModuleCat.{0} ℤ)
    (f : (toSSet.obj X) _⦋n⦌ → T) :
    (normalizedSingularChains ℤ X).X (n : ℕ) ⟶ T :=
  (((toSSet.obj X).normalizedChainComplex (ModuleCat.of ℤ ℤ)).extendXIso
    ComplexShape.embeddingDownNatToInt (i := n) rfl).hom ≫
  Cofan.IsColimit.desc ((toSSet.obj X).isColimitCofanNormalizedChainComplex
    (ModuleCat.of ℤ ℤ) n) (fun σ => ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ T (f σ.1)))

lemma chainsDesc_chain {X : TopCat.{0}} {n : ℕ} {T : ModuleCat.{0} ℤ}
    (f : (toSSet.obj X) _⦋n⦌ → T) (σ : (toSSet.obj X) _⦋n⦌)
    (hσ : σ ∈ (toSSet.obj X).nonDegenerate n) :
    (chainsDesc n T f).hom (normalizedSimplexChain ℤ X σ) = f σ := by
  have hfac := Cofan.IsColimit.fac ((toSSet.obj X).isColimitCofanNormalizedChainComplex
    (ModuleCat.of ℤ ℤ) n) (fun σ => ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ T (f σ.1)))
    ⟨σ, hσ⟩
  have := congrArg (fun φ => φ.hom (1 : ℤ)) hfac
  rw [ZeroChains.chain_def, chainsDesc]
  erw [ModuleCat.comp_apply, iso_inv_hom_apply ℤ]
  refine this.trans ?_
  exact T.isModule.one_smul _

lemma mem_nonDegenerate_zero {X : TopCat.{0}} (σ : (toSSet.obj X) _⦋0⦌) :
    σ ∈ (toSSet.obj X).nonDegenerate 0 := by
  rw [SSet.nondegenerate_zero]; trivial

section Pair

variable (O : Set line)

/-- The inclusion `C_*(O; ℤ) → C_*(ℝ; ℤ)`. -/
noncomputable abbrev inclO := (normalizedSingularChainFunctor ℤ).map (pair line O).hom

/-- The projection `C_*(ℝ; ℤ) → C_*(ℝ, O; ℤ)`. -/
noncomputable abbrev projO := cokernel.π (inclO O)

/-- The relative chains `C_*(ℝ, O; ℤ)`. -/
noncomputable abbrev relO := relativeSingularChains ℤ (pair line O)

/-- The projection is degreewise the cokernel of the inclusion. -/
noncomputable def projIsColimitO (k : ℤ) :=
  isColimitCoforkMapOfIsColimit' (HomologicalComplex.eval _ (ComplexShape.down ℤ) k)
    (cokernel.condition (inclO O)) (cokernelIsCokernel (inclO O))

instance (k : ℤ) : Epi ((projO O).f k) := epi_of_isColimit_cofork (projIsColimitO O k)

/-- The projection `C_k(ℝ) → C_k(ℝ, O)` as a linear map. -/
noncomputable def pr (k : ℤ) :
    (normalizedSingularChains ℤ line).X k →ₗ[ℤ] (relO O).X k :=
  ((projO O).f k).hom

lemma pr_d (k l : ℤ) (x : (normalizedSingularChains ℤ line).X k) :
    pr O l (((normalizedSingularChains ℤ line).d k l).hom x) =
      ((relO O).d k l).hom (pr O k x) :=
  (congrArg (fun φ => φ.hom x) ((projO O).comm k l)).symm

/-- The class map `Z_1(ℝ, O) → H_1(ℝ, O)` as a linear map. -/
noncomputable def hπ :
    (relO O).cycles 1 →ₗ[ℤ]
      (relativeSingularHomologyFunctor ℤ ((1 : ℕ) : ℤ)).obj (pair line O) :=
  ((relO O).homologyπ 1).hom

variable {O}

lemma exists_liftO {n : ℕ} (τ : (toSSet.obj line) _⦋n⦌)
    (h : ∀ x, line.toSSetObjEquiv _ τ x ∈ O) :
    ∃ τ' : (toSSet.obj (pair line O).left) _⦋n⦌,
      (toSSet.map (pair line O).hom).app _ τ' = τ :=
  ⟨((pair line O).left.toSSetObjEquiv _).symm
      ⟨fun x => ⟨line.toSSetObjEquiv _ τ x, h x⟩, by fun_prop⟩,
    (line.toSSetObjEquiv _).injective (ContinuousMap.ext fun _ => rfl)⟩

lemma proj_chain_eq_zeroO {n : ℕ} (τ : (toSSet.obj line) _⦋n⦌)
    (h : ∀ x, line.toSSetObjEquiv _ τ x ∈ O) :
    pr O n (normalizedSimplexChain ℤ line τ) = 0 := by
  obtain ⟨τ', rfl⟩ := exists_liftO τ h
  erw [← ZeroChains.chain_map (R := ℤ) (pair line O).hom τ', ← ModuleCat.comp_apply,
    ← HomologicalComplex.comp_f, cokernel.condition]
  rfl

lemma proj_seg_eq_zero {p q : ℝ} (h : segment ℝ p q ⊆ O) :
    pr O 1 (normalizedSimplexChain ℤ line (aff ![p, q])) = 0 :=
  proj_chain_eq_zeroO _ fun t => h (aff_mem_segment p q t)

lemma proj_pt_eq_zero {a : ℝ} (h : a ∈ O) :
    pr O 0 (normalizedSimplexChain ℤ line (aff ![a])) = 0 :=
  proj_chain_eq_zeroO _ fun t => by
    change ∑ i, (t : Fin 1 → ℝ) i * ![a] i ∈ O
    rw [stdSimplex_zero_eq t]
    simpa using h

/-- The map `ℤ → C_1(ℝ, O; ℤ)`, `1 ↦ [c]`. -/
noncomputable def cycMapO (c : (normalizedSingularChains ℤ line).X 1) :
    ModuleCat.of ℤ ℤ ⟶ (relO O).X 1 :=
  ConcreteCategory.ofHom (C := ModuleCat ℤ) (X := ModuleCat.of ℤ ℤ) (Y := (relO O).X 1)
    (@LinearMap.toSpanSingleton ℤ ((relO O).X 1) _ _ ((relO O).X 1).isModule
      (pr O 1 c))

lemma cycMapO_one (c : (normalizedSingularChains ℤ line).X 1) :
    (cycMapO (O := O) c).hom 1 = pr O 1 c :=
  ((relO O).X 1).isModule.one_smul _

/-- The relative cycle of a chain `c ∈ C_1(ℝ)` with boundary in `O`. -/
noncomputable def cycO (c : (normalizedSingularChains ℤ line).X 1)
    (hc : pr O 0 (((normalizedSingularChains ℤ line).d 1 0).hom c) = 0) :
    (relO O).cycles 1 :=
  ((relO O).liftCycles (cycMapO c) 0 (by rw [ChainComplex.next]; norm_num) (by
        ext
        rw [ModuleCat.comp_apply, cycMapO_one]
        erw [← ModuleCat.comp_apply, (projO O).comm 1 0]
        exact hc)).hom 1

lemma iCycles_cycO (c : (normalizedSingularChains ℤ line).X 1)
    (hc : pr O 0 (((normalizedSingularChains ℤ line).d 1 0).hom c) = 0) :
    ((relO O).iCycles 1).hom (cycO c hc) = pr O 1 c := by
  rw [cycO, ← ModuleCat.comp_apply, HomologicalComplex.liftCycles_i, cycMapO_one]

/-- The class `[c] ∈ H_1(ℝ, O; ℤ)` of such a chain. -/
noncomputable def clsO (c : (normalizedSingularChains ℤ line).X 1)
    (hc : pr O 0 (((normalizedSingularChains ℤ line).d 1 0).hom c) = 0) :
    (relativeSingularHomologyFunctor ℤ ((1 : ℕ) : ℤ)).obj (pair line O) :=
  hπ O (cycO c hc)

lemma proj_restrict {O O' : Set line} (h : O ⊆ O') :
    projO O ≫
      (coker _).map ((normalizedSingularChainFunctor ℤ).mapArrow.map (pairRestrict line h)) =
      projO O' := by
  simp only [coker_map]
  erw [cokernel.π_desc]
  change (normalizedSingularChainFunctor ℤ).map (𝟙 line) ≫ _ = _
  rw [CategoryTheory.Functor.map_id]
  exact Category.id_comp _

lemma restrict_clsO {O O' : Set line} (h : O ⊆ O')
    (c : (normalizedSingularChains ℤ line).X 1)
    (hc : pr O 0 (((normalizedSingularChains ℤ line).d 1 0).hom c) = 0)
    (hc' : pr O' 0 (((normalizedSingularChains ℤ line).d 1 0).hom c) = 0) :
    ((relativeSingularHomologyFunctor ℤ ((1 : ℕ) : ℤ)).map (pairRestrict line h)).hom
      (clsO c hc) = clsO c hc' := by
  let φ := (coker _).map ((normalizedSingularChainFunctor ℤ).mapArrow.map (pairRestrict line h))
  change (HomologicalComplex.homologyMap φ 1).hom (((relO O).homologyπ 1).hom _) = _
  erw [← ModuleCat.comp_apply, HomologicalComplex.homologyπ_naturality, ModuleCat.comp_apply]
  rw [clsO]
  congr 1
  apply (ModuleCat.mono_iff_injective ((relO O').iCycles 1)).1 inferInstance
  erw [← ModuleCat.comp_apply, HomologicalComplex.cyclesMap_i, ModuleCat.comp_apply,
    iCycles_cycO, iCycles_cycO, ← ModuleCat.comp_apply, ← HomologicalComplex.comp_f,
    proj_restrict]
  rfl

end Pair

/-- The chain `[p, q] ∈ C_1(ℝ)` of the affine path from `p` to `q`. -/
noncomputable abbrev seg (p q : ℝ) : (normalizedSingularChains ℤ line).X 1 :=
  normalizedSimplexChain ℤ line (aff ![p, q])

/-- The chain `[a] ∈ C_0(ℝ)`. -/
noncomputable abbrev pt (a : ℝ) : (normalizedSingularChains ℤ line).X 0 :=
  normalizedSimplexChain ℤ line (aff ![a])

/-- The chain `[p, q, r] ∈ C_2(ℝ)` of the affine triangle. -/
noncomputable abbrev tri (p q r : ℝ) : (normalizedSingularChains ℤ line).X 2 :=
  normalizedSimplexChain ℤ line (aff ![p, q, r])

lemma d_seg (p q : ℝ) :
    ((normalizedSingularChains ℤ line).d 1 0).hom (seg p q) = pt q - pt p := by
  have h := ZeroChains.chain_d (R := ℤ) (X := line) (n := 0) (aff ![p, q])
  rw [Fin.sum_univ_two, δ_aff, δ_aff, vec_two_comp_zero, vec_two_comp_one] at h
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one] at h
  refine h.trans ?_
  rw [sub_eq_add_neg]
  congr 1
  exact neg_one_zsmul _

lemma d_tri (p q r : ℝ) :
    ((normalizedSingularChains ℤ line).d 2 1).hom (tri p q r) =
      seg q r - seg p r + seg p q := by
  have h := ZeroChains.chain_d (R := ℤ) (X := line) (n := 1) (aff ![p, q, r])
  rw [Fin.sum_univ_three, δ_aff, δ_aff, δ_aff, vec_three_comp_zero, vec_three_comp_one,
    vec_three_comp_two] at h
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul, Fin.val_two,
    even_two, Even.neg_pow, one_pow] at h
  exact h.trans (by abel)

section Pair

variable {O : Set line}

lemma hseg {p q : ℝ} (hp : p ∈ O) (hq : q ∈ O) :
    pr O 0 (((normalizedSingularChains ℤ line).d 1 0).hom (seg p q)) = 0 := by
  rw [d_seg]
  rw [map_sub, proj_pt_eq_zero hq, proj_pt_eq_zero hp, sub_zero]

/-- Two relative `1`-chains differing by a relative boundary have the same class. -/
lemma clsO_eq {c c' : (normalizedSingularChains ℤ line).X 1}
    (hc : pr O 0 (((normalizedSingularChains ℤ line).d 1 0).hom c) = 0)
    (hc' : pr O 0 (((normalizedSingularChains ℤ line).d 1 0).hom c') = 0)
    (b : (normalizedSingularChains ℤ line).X 2)
    (hb : pr O 1 (c - c') = pr O 1 (((normalizedSingularChains ℤ line).d 2 1).hom b)) :
    clsO c hc = clsO c' hc' := by
  rw [← sub_eq_zero, clsO, clsO, ← map_sub]
  have e : cycO c hc - cycO c' hc' = ((relO O).toCycles 2 1).hom (pr O 2 b) := by
    apply (ModuleCat.mono_iff_injective ((relO O).iCycles 1)).1 inferInstance
    rw [map_sub, iCycles_cycO, iCycles_cycO, ← map_sub, hb, ← ModuleCat.comp_apply,
      HomologicalComplex.toCycles_i, pr_d]
  rw [e]
  change ((relO O).toCycles 2 1 ≫ (relO O).homologyπ 1).hom _ = 0
  rw [HomologicalComplex.toCycles_comp_homologyπ]
  rfl

/-- The class `[p, q] ∈ H_1(ℝ, O; ℤ)` of an affine path with endpoints in `O`. -/
noncomputable def segCls (O : Set line) (p q : ℝ) (hp : p ∈ O) (hq : q ∈ O) :
    (relativeSingularHomologyFunctor ℤ ((1 : ℕ) : ℤ)).obj (pair line O) :=
  clsO (seg p q) (hseg hp hq)

/-- Moving the endpoints of an affine path inside `O` does not change its class. -/
lemma segCls_eq {p q p' q' : ℝ} (hp : segment ℝ p p' ⊆ O) (hq : segment ℝ q q' ⊆ O) :
    segCls O p q (hp (left_mem_segment ℝ p p')) (hq (left_mem_segment ℝ q q')) =
      segCls O p' q' (hp (right_mem_segment ℝ p p')) (hq (right_mem_segment ℝ q q')) := by
  refine clsO_eq _ _ (tri p q q' - tri p p' q') ?_
  have e1 := proj_seg_eq_zero hp
  have e2 := proj_seg_eq_zero hq
  rw [map_sub, map_sub, d_tri, d_tri, map_sub, map_add, map_sub, map_add, map_sub, e1, e2]
  abel

lemma clsO_smul (r : ℤ) {c : (normalizedSingularChains ℤ line).X 1}
    (hc : pr O 0 (((normalizedSingularChains ℤ line).d 1 0).hom c) = 0)
    (hrc : pr O 0 (((normalizedSingularChains ℤ line).d 1 0).hom (r • c)) = 0) :
    clsO (r • c) hrc = r • clsO c hc := by
  rw [clsO, clsO, ← map_zsmul]
  congr 1
  apply (ModuleCat.mono_iff_injective ((relO O).iCycles 1)).1 inferInstance
  rw [map_zsmul, iCycles_cycO, iCycles_cycO, map_zsmul]

end Pair

/-- The value of a `0`-simplex of `ℝ`. -/
noncomputable def val0 (σ : (toSSet.obj line) _⦋0⦌) : ℝ :=
  line.toSSetObjEquiv _ σ (stdSimplex.vertex 0)

lemma val0_aff (a : ℝ) : val0 (aff ![a]) = a := by
  change ∑ i, (stdSimplex.vertex (S := ℝ) (0 : Fin 1) : Fin 1 → ℝ) i * ![a] i = a
  simp

lemma val0_δ (τ : (toSSet.obj line) _⦋1⦌) (i : Fin 2) :
    val0 ((toSSet.obj line).δ i τ) =
      line.toSSetObjEquiv _ τ (stdSimplex.vertex (i.succAbove 0)) := by
  change line.toSSetObjEquiv _ τ (stdSimplex.map i.succAbove (stdSimplex.vertex 0)) = _
  rw [stdSimplex.map_vertex]

/-- `χ_S : C_0(ℝ; ℤ) → ℤ`, `[a] ↦ 1_S(a)`. -/
noncomputable def chi (S : Set ℝ) : (normalizedSingularChains ℤ line).X 0 →ₗ[ℤ] ℤ :=
  (chainsDesc 0 (ModuleCat.of ℤ ℤ) fun σ => S.indicator (fun _ => (1 : ℤ)) (val0 σ)).hom

lemma chi_chain (S : Set ℝ) (σ : (toSSet.obj line) _⦋0⦌) :
    chi S (normalizedSimplexChain ℤ line σ) = S.indicator (fun _ => (1 : ℤ)) (val0 σ) :=
  chainsDesc_chain _ σ (mem_nonDegenerate_zero σ)

lemma chi_pt (S : Set ℝ) (a : ℝ) : chi S (pt a) = S.indicator (fun _ => (1 : ℤ)) a := by
  rw [pt, chi_chain, val0_aff]

/-- The differential `C_1(ℝ) → C_0(ℝ)` as a linear map. -/
noncomputable def d10 : (normalizedSingularChains ℤ line).X 1 →ₗ[ℤ]
    (normalizedSingularChains ℤ line).X 0 :=
  ((normalizedSingularChains ℤ line).d 1 0).hom

lemma d10_chain (τ : (toSSet.obj line) _⦋1⦌) :
    d10 (normalizedSimplexChain ℤ line τ) =
      normalizedSimplexChain ℤ line ((toSSet.obj line).δ 0 τ) -
        normalizedSimplexChain ℤ line ((toSSet.obj line).δ 1 τ) := by
  have h := ZeroChains.chain_d (R := ℤ) (X := line) (n := 0) τ
  rw [Fin.sum_univ_two] at h
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one] at h
  refine h.trans ?_
  rw [sub_eq_add_neg]
  congr 1
  exact neg_one_zsmul _

lemma chi_d10_chain (S : Set ℝ) (τ : (toSSet.obj line) _⦋1⦌) :
    chi S (d10 (normalizedSimplexChain ℤ line τ)) =
      S.indicator (fun _ => (1 : ℤ)) (line.toSSetObjEquiv _ τ (stdSimplex.vertex 1)) -
        S.indicator (fun _ => (1 : ℤ)) (line.toSSetObjEquiv _ τ (stdSimplex.vertex 0)) := by
  rw [d10_chain, map_sub, chi_chain, chi_chain, val0_δ, val0_δ]
  rfl

lemma chi_univ_d10 (x : (normalizedSingularChains ℤ line).X 1) :
    chi Set.univ (d10 x) = 0 := by
  have : ModuleCat.ofHom (chi Set.univ ∘ₗ d10) = 0 :=
    ZeroChains.chains_hom_ext (n := 1) fun τ _ => by
      change chi Set.univ (d10 _) = 0
      rw [chi_d10_chain]
      simp
  exact congrArg (fun φ => φ.hom x) this

lemma d_d10 (b : (normalizedSingularChains ℤ line).X 2) :
    d10 (((normalizedSingularChains ℤ line).d 2 1).hom b) = 0 := by
  change ((normalizedSingularChains ℤ line).d 2 1 ≫
    (normalizedSingularChains ℤ line).d 1 0).hom b = 0
  rw [HomologicalComplex.d_comp_d]
  rfl

/-- A path in `ℝ` avoiding `y` has both endpoints on the same side of `y`. -/
lemma same_side (y : ℝ) (f : C(stdSimplex ℝ (Fin 2), ℝ)) (hf : ∀ t, f t ≠ y) :
    (y < f (stdSimplex.vertex 1) ↔ y < f (stdSimplex.vertex 0)) := by
  haveI : PreconnectedSpace (stdSimplex ℝ (Fin 2)) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin 2)).isPreconnected
  have h1 := intermediate_value_univ (stdSimplex.vertex 0) (stdSimplex.vertex 1) f.continuous
  have h2 := intermediate_value_univ (stdSimplex.vertex 1) (stdSimplex.vertex 0) f.continuous
  constructor
  · intro h
    by_contra h'
    obtain ⟨t, ht⟩ := h1 ⟨not_lt.1 h', h.le⟩
    exact hf t ht
  · intro h
    by_contra h'
    obtain ⟨t, ht⟩ := h2 ⟨not_lt.1 h', h.le⟩
    exact hf t ht

section Cross

variable (y : ℝ)

lemma chi_d10_avoid (τ : (toSSet.obj line) _⦋1⦌) (hτ : ∀ t, line.toSSetObjEquiv _ τ t ≠ y) :
    chi (Set.Ioi y) (d10 (normalizedSimplexChain ℤ line τ)) = 0 := by
  rw [chi_d10_chain]
  have := same_side y (line.toSSetObjEquiv _ τ) hτ
  by_cases h : y < line.toSSetObjEquiv _ τ (stdSimplex.vertex 0)
  · simp [Set.indicator_apply, h, this.2 h]
  · simp [Set.indicator_apply, h, mt this.1 h]

lemma chi_d10_incl (x : ((normalizedSingularChainFunctor ℤ).obj (pair line {y}ᶜ).left).X 1) :
    chi (Set.Ioi y) (d10 (((inclO {y}ᶜ).f 1).hom x)) = 0 := by
  have : ModuleCat.ofHom (chi (Set.Ioi y) ∘ₗ d10 ∘ₗ ((inclO {y}ᶜ).f 1).hom) = 0 :=
    ZeroChains.chains_hom_ext (X := (pair line {y}ᶜ).left) (n := 1) fun σ _ => by
      change chi (Set.Ioi y) (d10 (((inclO {y}ᶜ).f ((1 : ℕ) : ℤ)).hom _)) = 0
      erw [ZeroChains.chain_map]
      exact chi_d10_avoid y _ fun t => ((pair line {y}ᶜ).left.toSSetObjEquiv _ σ t).2
  exact congrArg (fun φ => φ.hom x) this

/-- The crossing number on `C_1(ℝ)`, `c ↦ χ_{(y, ∞)}(∂c)`. -/
noncomputable def crossHom : (normalizedSingularChains ℤ line).X 1 ⟶ ModuleCat.of ℤ ℤ :=
  ModuleCat.ofHom (chi (Set.Ioi y) ∘ₗ d10)

lemma incl_crossHom : (inclO {y}ᶜ).f 1 ≫ crossHom y = 0 := by
  ext x
  exact chi_d10_incl y x

/-- The crossing number on `C_1(ℝ, ℝ - y)`. -/
noncomputable def crossRel : (relO {y}ᶜ).X 1 ⟶ ModuleCat.of ℤ ℤ :=
  (CokernelCofork.IsColimit.desc' (projIsColimitO {y}ᶜ 1) (crossHom y) (incl_crossHom y)).1

lemma proj_crossRel : (projO {y}ᶜ).f 1 ≫ crossRel y = crossHom y :=
  (CokernelCofork.IsColimit.desc' (projIsColimitO {y}ᶜ 1) (crossHom y) (incl_crossHom y)).2

lemma d_crossRel : (relO {y}ᶜ).d 2 1 ≫ crossRel y = 0 := by
  suffices (projO {y}ᶜ).f 2 ≫ (relO {y}ᶜ).d 2 1 ≫ crossRel y = 0 from
    (cancel_epi ((projO {y}ᶜ).f 2)).1 (this.trans comp_zero.symm)
  erw [← Category.assoc, (projO {y}ᶜ).comm 2 1, Category.assoc, proj_crossRel]
  ext b
  exact congrArg (chi (Set.Ioi y)) (d_d10 b) |>.trans (map_zero _)

/-- The crossing number `Ψ_y : H_1(ℝ, ℝ - y; ℤ) → ℤ`. -/
noncomputable def crossHomology : (relO {y}ᶜ).homology 1 ⟶ ModuleCat.of ℤ ℤ :=
  (CokernelCofork.IsColimit.desc' ((relO {y}ᶜ).homologyIsCokernel 2 1
    (by rw [ChainComplex.prev]; norm_num)) ((relO {y}ᶜ).iCycles 1 ≫ crossRel y)
    (by rw [← Category.assoc, HomologicalComplex.toCycles_i, d_crossRel y])).1

lemma π_crossHomology :
    (relO {y}ᶜ).homologyπ 1 ≫ crossHomology y = (relO {y}ᶜ).iCycles 1 ≫ crossRel y :=
  (CokernelCofork.IsColimit.desc' ((relO {y}ᶜ).homologyIsCokernel 2 1
    (by rw [ChainComplex.prev]; norm_num)) ((relO {y}ᶜ).iCycles 1 ≫ crossRel y)
    (by rw [← Category.assoc, HomologicalComplex.toCycles_i, d_crossRel y])).2

/-- `Ψ_y` as a linear map on `H_1(ℝ, ℝ - y; ℤ)`. -/
noncomputable def crossLin :
    (relativeSingularHomologyFunctor ℤ ((1 : ℕ) : ℤ)).obj (pair line {y}ᶜ) →ₗ[ℤ] ℤ :=
  (crossHomology y).hom

lemma crossHomology_clsO (c : (normalizedSingularChains ℤ line).X 1)
    (hc : pr {y}ᶜ 0 (((normalizedSingularChains ℤ line).d 1 0).hom c) = 0) :
    crossLin y (clsO c hc) = chi (Set.Ioi y) (d10 c) := by
  change ((relO {y}ᶜ).homologyπ 1 ≫ crossHomology y).hom _ = _
  rw [π_crossHomology, ModuleCat.comp_apply, iCycles_cycO]
  exact congrArg (fun φ => φ.hom c) (proj_crossRel y)

variable {y} {p q : ℝ} (hp : p < y) (hq : y < q)

include hp hq in
lemma crossHomology_seg :
    crossLin y (segCls {y}ᶜ p q hp.ne hq.ne') = 1 := by
  unfold segCls
  rw [crossHomology_clsO]
  change chi (Set.Ioi y) (((normalizedSingularChains ℤ line).d 1 0).hom (seg p q)) = 1
  rw [d_seg, map_sub, chi_pt, chi_pt]
  simp [Set.indicator_apply, hq, not_lt.2 hp.le]

/-- The retraction of `0`-chains onto `p` and `q`: `[a] ↦ [b(a), a]`, `b(a) = q` if `a > y`,
else `p`. -/
noncomputable def retr (y p q : ℝ) : (normalizedSingularChains ℤ line).X 0 →ₗ[ℤ]
    (normalizedSingularChains ℤ line).X 1 :=
  (chainsDesc 0 ((normalizedSingularChains ℤ line).X 1) fun σ =>
    seg (if y < val0 σ then q else p) (val0 σ)).hom

lemma retr_pt (a : ℝ) : retr y p q (pt a) = seg (if y < a then q else p) a := by
  rw [pt, retr, chainsDesc_chain _ _ (mem_nonDegenerate_zero _), val0_aff]

lemma d10_retr (e : (normalizedSingularChains ℤ line).X 0) :
    d10 (retr y p q e) = e - LinearMap.toSpanSingleton ℤ _ (pt p)
      (chi Set.univ e - chi (Set.Ioi y) e) - LinearMap.toSpanSingleton ℤ _ (pt q)
        (chi (Set.Ioi y) e) := by
  have : ModuleCat.ofHom (d10 ∘ₗ retr y p q) = ModuleCat.ofHom (LinearMap.id -
      LinearMap.toSpanSingleton ℤ _ (pt p) ∘ₗ (chi Set.univ - chi (Set.Ioi y)) -
      LinearMap.toSpanSingleton ℤ _ (pt q) ∘ₗ chi (Set.Ioi y)) :=
    ZeroChains.chains_hom_ext (n := 0) fun σ _ => by
      obtain ⟨a, rfl⟩ : ∃ a, σ = aff ![a] := ⟨_, eq_aff_zero σ⟩
      simp only [ModuleCat.hom_ofHom, LinearMap.comp_apply, LinearMap.sub_apply,
        LinearMap.id_apply]
      rw [← pt, retr_pt, chi_pt, chi_pt]
      change ((normalizedSingularChains ℤ line).d 1 0).hom _ = _
      rw [d_seg]
      by_cases h : y < a
      · simp [h, -LinearMap.toSpanSingleton_apply]
        exact (((normalizedSingularChains ℤ line).X 0).isModule.one_smul _).symm
      · simp [h, -LinearMap.toSpanSingleton_apply]
        exact (((normalizedSingularChains ℤ line).X 0).isModule.one_smul _).symm
  exact congrArg (fun φ => φ.hom e) this

include hp hq in
lemma pr_retr_incl : (inclO {y}ᶜ).f 0 ≫ ModuleCat.ofHom (retr y p q) ≫ (projO {y}ᶜ).f 1 = 0 := by
  refine ZeroChains.chains_hom_ext (X := (pair line {y}ᶜ).left) (n := 0) fun σ _ => ?_
  change pr {y}ᶜ 1 (retr y p q (((inclO {y}ᶜ).f ((0 : ℕ) : ℤ)).hom _)) = 0
  erw [ZeroChains.chain_map]
  have hne : ∀ τ : (toSSet.obj line) _⦋0⦌, val0 τ ≠ y →
      pr {y}ᶜ 1 (retr y p q (normalizedSimplexChain ℤ line τ)) = 0 := fun τ hτ => by
    obtain ⟨a, rfl⟩ : ∃ a, τ = aff ![a] := ⟨_, eq_aff_zero τ⟩
    rw [val0_aff] at hτ
    rw [← pt, retr_pt]
    by_cases h : y < a
    · rw [if_pos h]
      exact proj_seg_eq_zero fun z hz => ne_of_gt ((convex_Ioi y).segment_subset hq h hz)
    · rw [if_neg h]
      exact proj_seg_eq_zero fun z hz =>
        ne_of_lt ((convex_Iio y).segment_subset hp (lt_of_le_of_ne (not_lt.1 h) hτ) hz)
  exact hne _ ((pair line {y}ᶜ).left.toSSetObjEquiv _ σ (stdSimplex.vertex 0)).2

include hp hq in
/-- `H_1(ℝ, ℝ - y; ℤ)` is free on the class of an affine path from `p < y` to `q > y`. -/
theorem bijective_segCls :
    Function.Bijective (LinearMap.toSpanSingleton ℤ _ (segCls {y}ᶜ p q hp.ne hq.ne')) := by
  set z := segCls {y}ᶜ p q hp.ne hq.ne'
  have hz : crossLin y z = 1 := crossHomology_seg hp hq
  constructor
  · intro r r' h
    have := congrArg (crossLin y) h
    simpa only [LinearMap.toSpanSingleton_apply, map_smul, hz, smul_eq_mul, mul_one] using this
  · intro h
    obtain ⟨w, rfl⟩ := (ModuleCat.epi_iff_surjective ((relO {y}ᶜ).homologyπ 1)).1 inferInstance h
    obtain ⟨c, hc⟩ : ∃ c : (normalizedSingularChains ℤ line).X 1,
        pr {y}ᶜ 1 c = ((relO {y}ᶜ).iCycles 1).hom w :=
      (ModuleCat.epi_iff_surjective ((projO {y}ᶜ).f 1)).1 inferInstance _
    have hdc : pr {y}ᶜ 0 (((normalizedSingularChains ℤ line).d 1 0).hom c) = 0 := by
      rw [pr_d, hc, ← ModuleCat.comp_apply, HomologicalComplex.iCycles_d]
      rfl
    have hw : w = cycO c hdc :=
      (ModuleCat.mono_iff_injective ((relO {y}ᶜ).iCycles 1)).1 inferInstance
        (by rw [iCycles_cycO, ← hc])
    subst hw
    set r := chi (Set.Ioi y) (d10 c)
    refine ⟨r, ?_⟩
    obtain ⟨ζ, hζ⟩ := CokernelCofork.IsColimit.desc' (projIsColimitO {y}ᶜ 0)
      (ModuleCat.ofHom (retr y p q) ≫ (projO {y}ᶜ).f 1) (pr_retr_incl hp hq)
    have hprr : ∀ e, pr {y}ᶜ 1 (retr y p q e) = ζ.hom (pr {y}ᶜ 0 e) := fun e =>
      (congrArg (fun φ => φ.hom e) hζ).symm
    have hseg0 := hseg (O := {y}ᶜ) hp.ne hq.ne'
    have h1 : chi (Set.Ioi y) (d10 (seg p q)) = 1 := by
      change chi (Set.Ioi y) (((normalizedSingularChains ℤ line).d 1 0).hom (seg p q)) = 1
      rw [d_seg, map_sub, chi_pt, chi_pt]
      simp [Set.indicator_apply, hq, not_lt.2 hp.le]
    have hrs :
        pr {y}ᶜ 0 (((normalizedSingularChains ℤ line).d 1 0).hom (r • seg p q)) = 0 := by
      rw [map_zsmul, map_zsmul, hseg0]
      exact zsmul_zero r
    have hdc' : pr {y}ᶜ 0 (d10 (c - r • seg p q)) = 0 := by
      change pr _ 0 (((normalizedSingularChains ℤ line).d 1 0).hom _) = 0
      rw [map_sub, map_sub, hdc, hrs, sub_zero]
    have hchi : chi (Set.Ioi y) (d10 (c - r • seg p q)) = 0 := by
      rw [map_sub, map_zsmul, map_sub, map_zsmul, h1, smul_eq_mul, mul_one, sub_self]
    have hcyc : ((normalizedSingularChains ℤ line).d 1 0).hom
        ((c - r • seg p q) - retr y p q (d10 (c - r • seg p q))) = 0 := by
      change d10 ((c - r • seg p q) - retr y p q (d10 (c - r • seg p q))) = 0
      rw [map_sub, d10_retr, hchi, chi_univ_d10, sub_zero, map_zero, map_zero, sub_zero,
        sub_zero, sub_self]
    obtain ⟨b, hb⟩ := line_cycle_boundary _ hcyc
    have hpr : pr {y}ᶜ 1 (c - r • seg p q) =
        pr {y}ᶜ 1 (((normalizedSingularChains ℤ line).d 2 1).hom b) := by
      rw [hb, map_sub (pr {y}ᶜ 1) _ (retr y p q _), hprr, hdc']
      erw [map_zero]
      exact (sub_zero _).symm
    rw [LinearMap.toSpanSingleton_apply]
    change _ = clsO c hdc
    rw [clsO_eq hdc hrs b hpr, clsO_smul r hseg0 hrs]
    first
      | rfl
      | exact int_smul_eq_zsmul _ r z

end Cross

/-- The unit interval `(a - 1, a + 1)` around `a`. -/
def unitBall (a : ℝ) : Opens line := ⟨Set.Ioo (a - 1) (a + 1), isOpen_Ioo⟩

lemma mem_unitBall {a x : ℝ} : x ∈ (unitBall a : Set line) ↔ a - 1 < x ∧ x < a + 1 := Iff.rfl

/-- The cover of `ℝ` by the intervals `(a - 1, a + 1)`. -/
def lineCover : Set (Opens line) := Set.range unitBall

lemma left_notMem {U : Opens line} (hU : U ∈ lineCover) :
    hU.choose - 1 ∈ (U : Set line)ᶜ := by
  have h := hU.choose_spec
  generalize hU.choose = a at h ⊢
  subst h
  show ¬ (a - 1 < _ ∧ _ < a + 1)
  simp

lemma right_notMem {U : Opens line} (hU : U ∈ lineCover) :
    hU.choose + 1 ∈ (U : Set line)ᶜ := by
  have h := hU.choose_spec
  generalize hU.choose = a at h ⊢
  subst h
  show ¬ (a - 1 < _ ∧ _ < a + 1)
  simp

/-- The local fundamental class of `U = (a - 1, a + 1)`: the path from `a - 1` to `a + 1`. -/
noncomputable def lineCls (U : Opens line) (hU : U ∈ lineCover) :
    (relativeSingularHomologyFunctor ℤ ((1 : ℕ) : ℤ)).obj (pair line (U : Set line)ᶜ) :=
  segCls _ _ _ (left_notMem hU) (right_notMem hU)

lemma segment_subset_compl_inter {a b : ℝ} {U V : Opens line} (hU : unitBall a = U)
    (hV : unitBall b = V) (s t : ℝ) (hs : s = a - 1 ∧ t = b - 1 ∨ s = a + 1 ∧ t = b + 1) :
    segment ℝ s t ⊆ ((U : Set line) ∩ V)ᶜ := by
  intro z hz hzUV
  rw [← hU, ← hV] at hzUV
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hzUV
  rw [segment_eq_uIcc, Set.mem_uIcc] at hz
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hz with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> linarith

/-- The `ℤ`-orientation of `ℝ` in May's sense (May §3, p. 156): the cover by the intervals
`U = (a - 1, a + 1)` with the local fundamental classes `z_U = [a - 1, a + 1]`. -/
noncomputable def lineIntOrientation : ROrientation ℤ line 1 where
  cover := lineCover
  isCover x := ⟨unitBall x, ⟨x, rfl⟩, show x - 1 < x ∧ x < x + 1 by constructor <;> linarith⟩
  cls := lineCls
  isFundamental U hU x hx := by
    have ha := hU.choose_spec
    have hx' : x ∈ (unitBall hU.choose : Set line) := by rw [ha]; exact hx
    rw [mem_unitBall] at hx'
    have hp : hU.choose - 1 < x := hx'.1
    have hq : x < hU.choose + 1 := hx'.2
    rw [lineCls, segCls, restrict_clsO _ _ _ (hseg hp.ne hq.ne')]
    exact bijective_segCls hp hq
  compat U V hU hV _ := by
    unfold lineCls segCls
    rw [restrict_clsO _ _ _ (hseg
        (show hU.choose - 1 ∈ ((U : Set line) ∩ V)ᶜ from fun h => left_notMem hU h.1)
        (show hU.choose + 1 ∈ ((U : Set line) ∩ V)ᶜ from fun h => right_notMem hU h.1)),
      restrict_clsO _ _ _ (hseg
        (show hV.choose - 1 ∈ ((U : Set line) ∩ V)ᶜ from fun h => left_notMem hV h.2)
        (show hV.choose + 1 ∈ ((U : Set line) ∩ V)ᶜ from fun h => right_notMem hV h.2))]
    exact segCls_eq
      (segment_subset_compl_inter hU.choose_spec hV.choose_spec _ _ (Or.inl ⟨rfl, rfl⟩))
      (segment_subset_compl_inter hU.choose_spec hV.choose_spec _ _ (Or.inr ⟨rfl, rfl⟩))

section Rel

variable {X : TopCat.{0}} (B : Set X)

/-- The projection `C_k(X) → C_k(X, B)`. -/
abbrev prB (k : ℤ) : (normalizedSingularChains ℤ X).X k →ₗ[ℤ]
    (relativeSingularChains ℤ (pair X B)).X k :=
  ((cokernel.π ((normalizedSingularChainFunctor ℤ).map (pair X B).hom)).f k).hom

/-- The projection is degreewise the cokernel of the inclusion. -/
noncomputable def projIsColimitB (k : ℤ) :=
  isColimitCoforkMapOfIsColimit' (HomologicalComplex.eval _ (ComplexShape.down ℤ) k)
    (cokernel.condition ((normalizedSingularChainFunctor ℤ).map (pair X B).hom))
    (cokernelIsCokernel ((normalizedSingularChainFunctor ℤ).map (pair X B).hom))

variable {B}

lemma prB_chain_eq_zero {n : ℕ} (τ : (toSSet.obj X) _⦋n⦌)
    (h : ∀ t, X.toSSetObjEquiv _ τ t ∈ B) : prB B n (normalizedSimplexChain ℤ X τ) = 0 := by
  obtain ⟨τ', rfl⟩ : ∃ τ' : (toSSet.obj (pair X B).left) _⦋n⦌,
      (toSSet.map (pair X B).hom).app _ τ' = τ :=
    ⟨((pair X B).left.toSSetObjEquiv _).symm
        ⟨fun x => ⟨X.toSSetObjEquiv _ τ x, h x⟩, by fun_prop⟩,
      (X.toSSetObjEquiv _).injective (ContinuousMap.ext fun _ => rfl)⟩
  erw [← ZeroChains.chain_map (R := ℤ) (pair X B).hom τ', ← ModuleCat.comp_apply,
    ← HomologicalComplex.comp_f, cokernel.condition]
  rfl

lemma relMap_prB {Y : TopCat.{0}} {B' : Set Y} (φ : pair X B ⟶ pair Y B') (k : ℤ)
    (x : (normalizedSingularChains ℤ X).X k) :
    (((coker _).map ((normalizedSingularChainFunctor ℤ).mapArrow.map φ)).f k).hom (prB B k x) =
      prB B' k ((((normalizedSingularChainFunctor ℤ).map φ.right).f k).hom x) := by
  have : cokernel.π ((normalizedSingularChainFunctor ℤ).map (pair X B).hom) ≫
      (coker _).map ((normalizedSingularChainFunctor ℤ).mapArrow.map φ) =
      (normalizedSingularChainFunctor ℤ).map φ.right ≫
        cokernel.π ((normalizedSingularChainFunctor ℤ).map (pair Y B').hom) := by
    simp only [coker_map]
    erw [cokernel.π_desc]
    rfl
  exact congrArg (fun ψ => (ψ.f k).hom x) this

lemma isCycleOfClass_relMap {Y : TopCat.{0}} {B' : Set Y} (φ : pair X B ⟶ pair Y B') {k : ℤ}
    {x : (normalizedSingularChains ℤ X).X k}
    {c : (relativeSingularHomologyFunctor ℤ k).obj (pair X B)}
    (h : IsCycleOfClass (prB B k x) c) :
    IsCycleOfClass (prB B' k ((((normalizedSingularChainFunctor ℤ).map φ.right).f k).hom x))
      (((relativeSingularHomologyFunctor ℤ k).map φ).hom c) := by
  rw [← relMap_prB]
  exact ZeroChains.IsCycleOfClass.map _ h

end Rel

/-- A cycle plus a boundary is a cycle of the same class. -/
lemma isCycleOfClass_of_sub {C : ChainComplex (ModuleCat.{0} ℤ) ℤ} {k : ℤ} {x x' : C.X k}
    {c : C.homology k} (h : IsCycleOfClass x c) (b : C.X (k + 1))
    (hb : x' - x = (C.d (k + 1) k).hom b) : IsCycleOfClass x' c := by
  obtain ⟨y, hy, rfl⟩ := h
  refine ⟨y + (C.toCycles (k + 1) k).hom b, ?_, ?_⟩
  · rw [map_add, hy, ← ModuleCat.comp_apply, HomologicalComplex.toCycles_i, ← hb]
    abel
  · rw [map_add, ← ModuleCat.comp_apply, HomologicalComplex.toCycles_comp_homologyπ]
    simp

/-- A cycle has a class. -/
lemma exists_isCycleOfClass {C : ChainComplex (ModuleCat.{0} ℤ) ℤ} {k : ℤ} (x : C.X k)
    (hx : (C.d k (k - 1)).hom x = 0) : ∃ c, IsCycleOfClass x c := by
  let φ : ModuleCat.of ℤ ℤ ⟶ C.X k := ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ _ x)
  have hd : φ ≫ C.d k (k - 1) = 0 := by
    ext
    simp [φ, hx]
  refine ⟨(C.homologyπ k).hom ((C.liftCycles φ (k - 1) (by simp) hd).hom 1),
    (C.liftCycles φ (k - 1) (by simp) hd).hom 1, ?_, rfl⟩
  have := congrArg (fun f => f.hom (1 : ℤ)) (C.liftCycles_i φ (k - 1) (by simp) hd)
  exact this.trans (by
    simp only [φ, ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply]
    exact (C.X k).isModule.one_smul x)

/-- The circle `ℝ/ℤ`. -/
abbrev Circ : Type := AddCircle (1 : ℝ)

instance : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

lemma circ_coe_eq_coe {a b : ℝ} : (a : Circ) = b ↔ ∃ n : ℤ, b = a + n := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  refine ⟨fun ⟨n, hn⟩ => ⟨-n, ?_⟩, fun ⟨n, hn⟩ => ⟨-n, ?_⟩⟩
  · rw [zsmul_eq_mul, mul_one] at hn
    push_cast
    linarith
  · rw [zsmul_eq_mul, mul_one]
    push_cast
    linarith

lemma circ_coe_int (n : ℤ) : ((n : ℝ) : Circ) = ((0 : ℝ) : Circ) :=
  (circ_coe_eq_coe.2 ⟨n, by simp⟩).symm

/-- `x ↦ arctan x / π`, onto `(-1/2, 1/2)`. -/
def atn (x : ℝ) : ℝ := Real.arctan x / Real.pi

lemma atn_lt (x : ℝ) : atn x < 1 / 2 := by
  unfold atn
  rw [div_lt_iff₀ Real.pi_pos]
  linarith [Real.arctan_lt_pi_div_two x]

lemma lt_atn (x : ℝ) : -(1 / 2) < atn x := by
  unfold atn
  rw [lt_div_iff₀ Real.pi_pos]
  linarith [Real.neg_pi_div_two_lt_arctan x]

lemma continuous_atn : Continuous atn := Real.continuous_arctan.div_const _

lemma atn_strictMono : StrictMono atn := fun _ _ h =>
  div_lt_div_of_pos_right (Real.arctan_strictMono h) Real.pi_pos

lemma atn_tan {s : ℝ} (h1 : -(1 / 2) < s) (h2 : s < 1 / 2) :
    atn (Real.tan (Real.pi * s)) = s := by
  unfold atn
  rw [Real.arctan_tan (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])]
  field_simp

lemma atn_zero : atn 0 = 0 := by simp [atn]

lemma atn_one : atn 1 = 1 / 4 := by
  unfold atn
  rw [Real.arctan_one]
  field_simp

lemma atn_neg_one : atn (-1) = -(1 / 4) := by
  unfold atn
  rw [Real.arctan_neg, Real.arctan_one]
  field_simp

lemma atn_coe_injective : Function.Injective fun x : ℝ => (atn x : Circ) := by
  intro x y h
  obtain ⟨n, hn⟩ := circ_coe_eq_coe.1 h
  have a : (n : ℝ) < 1 := by linarith [atn_lt x, lt_atn x, atn_lt y, lt_atn y]
  have b : (-1 : ℝ) < n := by linarith [atn_lt x, lt_atn x, atn_lt y, lt_atn y]
  have hn0 : n = 0 := by
    have a' : n < 1 := by exact_mod_cast a
    have b' : -1 < n := by exact_mod_cast b
    omega
  subst hn0
  exact (atn_strictMono.injective (by simpa using hn)).symm

lemma atn_coe_range :
    Set.range (fun x : ℝ => (atn x : Circ)) = {((1 / 2 : ℝ) : Circ)}ᶜ := by
  ext q
  simp only [Set.mem_range, Set.mem_compl_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, rfl⟩ h
    obtain ⟨n, hn⟩ := circ_coe_eq_coe.1 h
    have a : (n : ℝ) < 1 := by linarith [atn_lt x, lt_atn x]
    have b : (0 : ℝ) < n := by linarith [atn_lt x, lt_atn x]
    have a' : n < 1 := by exact_mod_cast a
    have b' : 0 < n := by exact_mod_cast b
    omega
  · intro hq
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective q
    have hs := toIcoMod_mem_Ico one_pos (-(1 / 2)) r
    have hrs : ((toIcoMod one_pos (-(1 / 2)) r : ℝ) : Circ) = (r : Circ) :=
      circ_coe_eq_coe.2 ⟨toIcoDiv one_pos (-(1 / 2)) r, by
        have := toIcoMod_add_toIcoDiv_zsmul one_pos (-(1 / 2)) r
        rw [zsmul_eq_mul, mul_one] at this
        linarith⟩
    have hne : toIcoMod one_pos (-(1 / 2)) r ≠ -(1 / 2) := by
      intro h
      rw [h] at hrs
      exact hq (hrs.symm.trans (circ_coe_eq_coe.2 ⟨1, by push_cast; ring⟩))
    have h1 : -(1 / 2) < toIcoMod one_pos (-(1 / 2)) r := lt_of_le_of_ne hs.1 (Ne.symm hne)
    have h2 : toIcoMod one_pos (-(1 / 2)) r < 1 / 2 := by linarith [hs.2]
    exact ⟨_, (congrArg (fun s : ℝ => (s : Circ)) (atn_tan h1 h2)).trans hrs⟩

lemma isOpenEmbedding_atn : Topology.IsOpenEmbedding atn := by
  have h1 : Topology.IsOpenEmbedding Real.arctan :=
    isOpen_Ioo.isOpenEmbedding_subtypeVal.comp
      Real.tanOrderIso.symm.toHomeomorph.isOpenEmbedding
  have h2 := (Homeomorph.mulRight₀ (Real.pi⁻¹) (inv_ne_zero Real.pi_ne_zero)).isOpenEmbedding
  convert h2.comp h1 using 1
  funext x
  simp [atn, div_eq_mul_inv]

lemma isEmbedding_atn_coe : Topology.IsEmbedding (fun x : ℝ => (atn x : Circ)) :=
  (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    ((AddCircle.continuous_mk' 1).comp continuous_atn) atn_coe_injective
    (QuotientAddGroup.isOpenMap_coe.comp isOpenEmbedding_atn.isOpenMap)).isEmbedding

/-- `ℝ⁺ ≃ₜ ℝ/ℤ`, `x ↦ arctan x / π`, `∞ ↦ 1/2`. -/
def circEquiv : OnePoint ℝ ≃ₜ Circ :=
  OnePoint.equivOfIsEmbeddingOfRangeEq _ _ isEmbedding_atn_coe atn_coe_range

lemma circEquiv_coe (x : ℝ) : circEquiv x = (atn x : Circ) := rfl

lemma circEquiv_infty : circEquiv OnePoint.infty = ((1 / 2 : ℝ) : Circ) := rfl

/-- `ℝ⁺` as a space. -/
abbrev circ : TopCat.{0} := TopCat.of (OnePoint line)

instance (n : ℕ) : SimplyConnectedSpace (stdSimplex ℝ (Fin (n + 1))) :=
  haveI := (convex_stdSimplex ℝ (Fin (n + 1))).contractibleSpace
    ⟨_, (stdSimplex.vertex (S := ℝ) (0 : Fin (n + 1))).2⟩
  inferInstance

instance (n : ℕ) : LocallyPathConnectedSpace (stdSimplex ℝ (Fin (n + 1))) := by
  refine LocallyPathConnectedSpace.of_bases (p := fun _ (ε : ℝ) => 0 < ε)
    (s := fun x ε => Subtype.val ⁻¹' Metric.ball x.1 ε) (fun x => ?_) (fun x ε hε => ?_)
  · rw [nhds_subtype]
    exact Metric.nhds_basis_ball.comap _
  · have h := ((convex_ball x.1 ε).inter (convex_stdSimplex ℝ (Fin (n + 1)))).isPathConnected
      ⟨x.1, Metric.mem_ball_self hε, x.2⟩
    convert h.preimage_coe Set.inter_subset_right using 1
    ext y
    simp

instance (n : ℕ) : PreconnectedSpace (stdSimplex ℝ (Fin (n + 1))) :=
  Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin (n + 1))).isPreconnected

lemma exists_lift {n : ℕ} (f : C(stdSimplex ℝ (Fin (n + 1)), Circ)) :
    ∃ L : C(stdSimplex ℝ (Fin (n + 1)), ℝ), ∀ t, ((L t : ℝ) : Circ) = f t := by
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (f (stdSimplex.vertex 0))
  obtain ⟨L, ⟨-, hL⟩, -⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
    f (stdSimplex.vertex 0) r hr
  exact ⟨L, fun t => congrFun hL t⟩

lemma floor_sub_eq {n : ℕ} (f : C(stdSimplex ℝ (Fin (n + 1)), Circ))
    (L L' : C(stdSimplex ℝ (Fin (n + 1)), ℝ)) (hL : ∀ t, ((L t : ℝ) : Circ) = f t)
    (hL' : ∀ t, ((L' t : ℝ) : Circ) = f t) (a b : stdSimplex ℝ (Fin (n + 1))) :
    ⌊L b⌋ - ⌊L a⌋ = ⌊L' b⌋ - ⌊L' a⌋ := by
  obtain ⟨m, hm⟩ := circ_coe_eq_coe.1 ((hL (stdSimplex.vertex 0)).trans (hL' _).symm)
  have : (L' : _ → ℝ) = fun t => L t + m :=
    (AddCircle.isCoveringMap_coe (1 : ℝ)).eq_of_comp_eq L'.continuous
      (L.continuous.add continuous_const) (funext fun t =>
        (hL' t).trans ((hL t).symm.trans (circ_coe_eq_coe.2 ⟨m, rfl⟩)))
      (stdSimplex.vertex 0) hm
  rw [this]
  simp [Int.floor_add_intCast]

/-- The winding number `⌊L v₁⌋ - ⌊L v₀⌋` of a path in `ℝ/ℤ` across `0`. -/
def winding (f : C(stdSimplex ℝ (Fin 2), Circ)) : ℤ :=
  ⌊(exists_lift f).choose (stdSimplex.vertex 1)⌋ - ⌊(exists_lift f).choose (stdSimplex.vertex 0)⌋

lemma winding_eq (f : C(stdSimplex ℝ (Fin 2), Circ)) (L : C(stdSimplex ℝ (Fin 2), ℝ))
    (hL : ∀ t, ((L t : ℝ) : Circ) = f t) :
    winding f = ⌊L (stdSimplex.vertex 1)⌋ - ⌊L (stdSimplex.vertex 0)⌋ :=
  floor_sub_eq f _ L (exists_lift f).choose_spec hL _ _

/-- A path in `ℝ/ℤ` avoiding `0` has winding number `0`. -/
lemma winding_eq_zero (f : C(stdSimplex ℝ (Fin 2), Circ))
    (hf : ∀ t, f t ≠ ((0 : ℝ) : Circ)) : winding f = 0 := by
  obtain ⟨L, hL⟩ := exists_lift f
  rw [winding_eq f L hL]
  have hI : ∀ n : ℤ, ∀ t, L t ≠ n := fun n t h => hf t (by rw [← hL t, h, circ_coe_int])
  rcases lt_trichotomy ⌊L (stdSimplex.vertex 0)⌋ ⌊L (stdSimplex.vertex 1)⌋ with h | h | h
  · obtain ⟨t, ht⟩ := intermediate_value_univ (stdSimplex.vertex 0) (stdSimplex.vertex 1)
      L.continuous ⟨(Int.floor_lt.1 (lt_of_lt_of_le h le_rfl) : _).le.trans' (le_refl _) |>.trans
        (le_refl _), Int.floor_le _⟩
    exact absurd ht (hI _ t)
  · rw [h, sub_self]
  · obtain ⟨t, ht⟩ := intermediate_value_univ (stdSimplex.vertex 1) (stdSimplex.vertex 0)
      L.continuous ⟨(Int.floor_lt.1 h).le, Int.floor_le _⟩
    exact absurd ht (hI _ t)

section IntervalModel

open ZeroChains

/-- The fibre interval `J = [-π/2, π/2]`. -/
abbrev ivJ : Set ℝ := Set.Icc (-(Real.pi / 2)) (Real.pi / 2)

/-- The stage `[0, n] × J ⊆ ℕ × J`. -/
abbrev ivStage (n : ℕ) : Set (of (ℕ × ivJ)) := {p | p.1 ≤ n}

lemma isClopen_ivStage (n : ℕ) : IsClopen (ivStage n) :=
  (isClopen_discrete (Set.Iic n)).preimage continuous_fst

instance (n : ℕ) : CompactSpace (of (ivStage n)) := by
  refine isCompact_iff_compactSpace.1 ?_
  have : ivStage n = Set.Iic n ×ˢ Set.univ := by ext; simp
  rw [this]
  exact (Set.finite_Iic n).isCompact.prod isCompact_univ

/-- The map of pairs `(X⁺, ∞) → (Y⁺, ∞)` extending a continuous `g : X → Y⁺`, `X` compact. -/
def compactCollapse {X Y : TopCat.{0}} [CompactSpace X] (g : C(X, OnePoint Y)) :
    pair (of (OnePoint X)) {OnePoint.infty} ⟶ pair (of (OnePoint Y)) {OnePoint.infty} :=
  Arrow.homMk (ofHom ⟨fun _ => ⟨OnePoint.infty, rfl⟩, continuous_const⟩)
    (ofHom (OnePoint.continuousMapMk g OnePoint.infty (by
      rw [Filter.empty_mem_iff_bot.1 (Filter.hasBasis_coclosedCompact.mem_iff.2
        ⟨Set.univ, ⟨isClosed_univ, isCompact_univ⟩, by simp⟩)]
      exact Filter.tendsto_bot)))
    (by
      ext ⟨x, hx⟩
      obtain rfl := Set.mem_singleton_iff.1 hx
      rfl)

/-- The collapse `[0, n'] × J → ([0, n] × J)⁺`, `(n, n'] × J ↦ ∞` (the open restriction). -/
def ivCollapse (n n' : ℕ) : C(of (ivStage n'), OnePoint (of (ivStage n))) where
  toFun y := if y.1.1 ≤ n then
    ((⟨(min y.1.1 n, y.1.2), show min y.1.1 n ≤ n from min_le_right _ _⟩ : ivStage n) :
      OnePoint (of (ivStage n)))
    else OnePoint.infty
  continuous_toFun := by
    refine Continuous.if (fun a ha => ?_) ?_ continuous_const
    · have hc : IsClopen ({y | y.1.1 ≤ n} : Set (of (ivStage n'))) :=
        (isClopen_ivStage n).preimage continuous_subtype_val
      rw [hc.frontier_eq] at ha
      exact ha.elim
    · refine OnePoint.continuous_coe.comp (Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _)
      · exact (continuous_of_discreteTopology (f := fun k : ℕ => min k n)).comp
          (continuous_fst.comp continuous_subtype_val)
      · exact continuous_snd.comp continuous_subtype_val

lemma ivCollapse_self (n : ℕ) :
    compactCollapse (ivCollapse n n) = 𝟙 _ :=
  Arrow.hom_ext _ _ (by ext ⟨x, hx⟩; exact Subtype.ext (Set.mem_singleton_iff.1 hx).symm)
    (by
      ext x
      induction x using OnePoint.rec with
      | infty => rfl
      | coe y =>
        show ivCollapse n n y = (y : OnePoint _)
        simp only [ivCollapse, ContinuousMap.coe_mk]
        rw [if_pos (show y.1.1 ≤ n from y.2)]
        exact congrArg _ (Subtype.ext (Prod.ext (min_eq_left (show y.1.1 ≤ n from y.2)) rfl)))

lemma ivCollapse_comp {n n' n'' : ℕ} (h : n ≤ n') :
    compactCollapse (ivCollapse n' n'') ≫ compactCollapse (ivCollapse n n') =
      compactCollapse (ivCollapse n n'') :=
  Arrow.hom_ext _ _ (by ext ⟨x, hx⟩; rfl)
    (by
      ext x
      induction x using OnePoint.rec with
      | infty => rfl
      | coe y =>
        show Option.elim (ivCollapse n' n'' y) OnePoint.infty (ivCollapse n n') =
          ivCollapse n n'' y
        simp only [ivCollapse, ContinuousMap.coe_mk]
        by_cases h1 : y.1.1 ≤ n
        · rw [if_pos (h1.trans h), if_pos h1]
          show (if min y.1.1 n' ≤ n then _ else _) = _
          rw [if_pos ((min_le_left _ _).trans h1)]
          congr 2
          simp [min_eq_left h1, min_eq_left (h1.trans h)]
        · rw [if_neg h1]
          by_cases h2 : y.1.1 ≤ n'
          · rw [if_pos h2]
            show (if min y.1.1 n' ≤ n then _ else _) = _
            rw [if_neg (by rwa [min_eq_left h2])]
          · rw [if_neg h2]
            rfl)

variable (R : Type) [CommRing R]

/-- The transition `H^BM_{m'}([0, n'] × J) → H^BM_m([0, n] × J)` (`m' + i = 1 = m + i`). -/
def ivTrans (i n n' m m' : ℕ) (hm : m + i = 1) (hm' : m' + i = 1) :
    onePointBorelMoore R (of (ivStage n')) m' ⟶ onePointBorelMoore R (of (ivStage n)) m := by
  obtain rfl : m' = m := by omega
  exact (relativeSingularHomologyFunctor R m').map (compactCollapse (ivCollapse n n'))

/-- The compatible families of representatives. -/
def ivCompat (i : ℕ) :
    Submodule R (∀ q : {p : ℕ × ℕ // p.2 + i = 1},
      onePointBorelMoore R (of (ivStage q.1.1)) q.1.2) where
  carrier := {x | ∀ n n' (_ : n ≤ n') m m' (hm : m + i = 1) (hm' : m' + i = 1),
    (ivTrans R i n n' m m' hm hm').hom (x ⟨(n', m'), hm'⟩) = x ⟨(n, m), hm⟩}
  add_mem' {a b} ha hb n n' h m m' hm hm' := by
    simp only [Pi.add_apply, map_add, ha n n' h m m' hm hm', hb n n' h m m' hm hm']
  zero_mem' _ _ _ _ _ _ _ := map_zero _
  smul_mem' r a ha n n' h m m' hm hm' := by
    simp only [Pi.smul_apply, map_smul, ha n n' h m m' hm hm']

/-- The stage `[0, n] × J` is a topological `1`-manifold on the dense set `[0, n] × (-π/2, π/2)`
(each point there has the chart `{k} × (-π/2, π/2) ≃ₜ ℝ ≃ₜ ℝ¹`). -/
lemma dense_ivStage_manifoldLocus (n : ℕ) : Dense ({y | ∃ U : Set (of (ivStage n)),
    IsOpen U ∧ y ∈ U ∧ Nonempty (U ≃ₜ EuclideanSpace ℝ (Fin 1))} : Set (of (ivStage n))) := by
  let I : Set ℝ := Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)
  have hsub : ({y | y.1.2.1 ∈ I} : Set (of (ivStage n))) ⊆ {y | ∃ U : Set (of (ivStage n)),
      IsOpen U ∧ y ∈ U ∧ Nonempty (U ≃ₜ EuclideanSpace ℝ (Fin 1))} := by
    intro y hy
    let U : Set (of (ivStage n)) := {p | p.1.1 = y.1.1 ∧ p.1.2.1 ∈ I}
    have hU : IsOpen U :=
      ((isOpen_discrete {y.1.1}).preimage (continuous_fst.comp continuous_subtype_val)).inter
        (isOpen_Ioo.preimage (continuous_subtype_val.comp
          (continuous_snd.comp continuous_subtype_val)))
    let e : U ≃ₜ I :=
      { toFun := fun p => ⟨p.1.1.2.1, p.2.2⟩
        invFun := fun s => ⟨⟨(y.1.1, ⟨s.1, Set.Ioo_subset_Icc_self s.2⟩), y.2⟩, rfl, s.2⟩
        left_inv := fun p => Subtype.ext (Subtype.ext (Prod.ext p.2.1.symm rfl))
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact ⟨U, hU, ⟨rfl, hy⟩, ⟨e.trans (Real.tanOrderIso.toHomeomorph.trans
      ((ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans
        (EuclideanSpace.equiv (Fin 1) ℝ).symm).toHomeomorph)⟩⟩
  refine Dense.mono hsub fun y => ?_
  let e : ivJ → of (ivStage n) := fun t => ⟨(y.1.1, t), y.2⟩
  have he : Continuous e := by fun_prop
  have hT : Dense ({t | t.1 ∈ I} : Set ivJ) := by
    rw [Subtype.dense_iff]
    have : ((↑) : ivJ → ℝ) '' ({t | t.1 ∈ I} : Set ivJ) = I :=
      Set.ext fun x => ⟨fun ⟨t, ht, hx⟩ => hx ▸ ht,
        fun hx => ⟨⟨x, Set.Ioo_subset_Icc_self hx⟩, hx, rfl⟩⟩
    rw [this, closure_Ioo (by linarith [Real.pi_pos])]
  have : y = e y.1.2 := rfl
  rw [this]
  exact closure_mono (Set.image_subset_iff.2 fun t ht => ht)
    (image_closure_subset_closure_image he ⟨y.1.2, hT.closure_eq ▸ Set.mem_univ _, rfl⟩)

/-- The point `(0, 0)` of `ℕ × J`. -/
def ivPt : ℕ × ivJ := (0, ⟨0, by constructor <;> linarith [Real.pi_pos]⟩)

/-- The point `(0, 0)` of the stage `[0, n] × J`. -/
def ivPt0 (n : ℕ) : of (ivStage n) := ⟨ivPt, Nat.zero_le n⟩

/-- The class `[(0, 0)] ∈ H^BM_0([0, n] × J) = H_0(([0, n] × J)⁺, ∞; R)`. -/
def ivPtClass (n : ℕ) : onePointBorelMoore R (of (ivStage n)) 0 :=
  (cls0 (pair (of (OnePoint (of (ivStage n)))) {OnePoint.infty})).hom
    (ZeroChains.pt _ ((ivPt0 n : of (ivStage n)) : OnePoint (of (ivStage n))))

lemma ivCollapse_ivPt0 {n n' : ℕ} :
    ivCollapse n n' (ivPt0 n') = ((ivPt0 n : of (ivStage n)) : OnePoint (of (ivStage n))) := by
  simp only [ivCollapse, ContinuousMap.coe_mk]
  rw [if_pos (show (ivPt0 n').1.1 ≤ n from Nat.zero_le n)]
  exact congrArg _ (Subtype.ext (Prod.ext (Nat.zero_min n) rfl))

lemma isClopen_range_coe {X : Type} [TopologicalSpace X] [CompactSpace X] :
    IsClopen (Set.range ((↑) : X → OnePoint X)) := by
  rw [← Set.image_univ]
  exact ⟨OnePoint.isClosed_image_coe.2 ⟨isClosed_univ, isCompact_univ⟩,
    OnePoint.isOpen_image_coe.2 isOpen_univ⟩

/-- The class `[(0, 0)] ∈ H_0(([0, n] × J)⁺, ∞; R)` has coefficient `1` on the compact stage. -/
lemma coeff_ivPtClass (n : ℕ) :
    (coeffRel (R := R) (P := pair (of (OnePoint (of (ivStage n)))) {OnePoint.infty})
      isClopen_range_coe (Set.eq_empty_iff_forall_notMem.2 fun q hq => by
        obtain ⟨a, ha⟩ := hq
        exact OnePoint.coe_ne_infty a (ha.trans (Set.mem_singleton_iff.1 q.2)))).hom
      (ivPtClass R n) = 1 := by
  refine (coeffRel_apply _ _ _ _ (isCycleOfClass_cls0 _ _)).trans ?_
  erw [chiF_pt, Set.indicator_of_mem (Set.mem_range_self _)]

/-- Over a nontrivial ring the class of `(0, 0)` is nonzero on every stage. -/
theorem ivPtClass_ne_zero [Nontrivial R] (n : ℕ) : ivPtClass R n ≠ 0 := fun h => by
  have := coeff_ivPtClass R n
  rw [h] at this
  erw [map_zero] at this
  exact zero_ne_one this

end IntervalModel

end Singular

section ConeSection

open MonoidalCategory

namespace ConeModel

/-- Coefficients: `ℚ`-vector spaces. -/
abbrev V : Type 1 := ModuleCat.{0} ℚ

/-- `- ⊗ Y` preserves colimits (through the braiding, from `Y ⊗ -`). -/
instance (Y : V) : PreservesColimitsOfSize.{0, 0} ((curriedTensor V).flip.obj Y) :=
  preservesColimits_of_natIso (F := tensorLeft Y)
    (NatIso.ofComponents (fun X => β_ Y X) fun f => by
      simp [BraidedCategory.braiding_naturality_right])

/-- Cochain complexes of `ℚ`-vector spaces, with their tensor product and shift. -/
abbrev Cx : Type 1 := CochainComplex V ℤ

/-- The points of the open cone `X ∪ {∗}` over a set `X`: the closed points `cl x` and the
generic point `gen`. -/
inductive ConePt (X : Type) : Type 1
  | cl : X → ConePt X
  | gen : ConePt X

namespace ConePt

variable {X : Type}

/-- The specialisation order: `cl x ≤ gen` (the generic point is open and dense). -/
def le : ConePt X → ConePt X → Prop
  | _, gen => True
  | cl x, cl y => x = y
  | gen, cl _ => False

instance : Preorder (ConePt X) where
  le := le
  le_refl p := by cases p <;> trivial
  le_trans p q r := by
    cases p <;> cases q <;> cases r <;> simp only [le] <;> first
      | exact fun _ _ => trivial | exact fun h h' => h.trans h' | exact fun h _ => h.elim
      | exact fun _ h => h.elim

lemma pt_le_gen (x : X) : (cl x : ConePt X) ≤ gen := trivial

lemma eq_of_pt_le_pt {x y : X} (h : (cl x : ConePt X) ≤ cl y) : x = y := h

lemma not_gen_le_pt (x : X) : ¬ (gen : ConePt X) ≤ cl x := id

/-- The map of cones induced by `f : X → Y`. -/
def map {Y : Type} (f : X → Y) : ConePt X → ConePt Y
  | cl x => cl (f x)
  | gen => gen

lemma map_mono {Y : Type} (f : X → Y) : Monotone (map f) := by
  rintro (x | _) (y | _) h
  · exact congrArg f (eq_of_pt_le_pt h)
  · exact trivial
  · exact (not_gen_le_pt _ h).elim
  · exact trivial

end ConePt

open ConePt

/-- Complexes of sheaves on the cone `X ∪ {∗}` (an Alexandrov space): functors from its
specialisation order to cochain complexes, i.e. complexes `K_x` at the closed points, `K_∗` at the
generic point, and the restrictions `K_x → K_∗`. -/
abbrev Sh (X : Type) : Type 1 := ConePt X ⥤ Cx

/-- The functor of cones induced by `f : X → Y`. -/
abbrev coneFunctor {X Y : Type} (f : X → Y) : ConePt X ⥤ ConePt Y := (map_mono f).functor

/-- The shift of `D(X)`, pointwise the shift of cochain complexes. -/
def coneShift (X : Type) : ShiftMkCore (Sh X) ℤ where
  F n := (Functor.whiskeringRight _ _ _).obj (shiftFunctor Cx n)
  zero := NatIso.ofComponents (fun M => Functor.isoWhiskerLeft M (shiftFunctorZero Cx ℤ) ≪≫
    M.rightUnitor) fun f => by ext; simp
  add a b := NatIso.ofComponents (fun M => Functor.isoWhiskerLeft M (shiftFunctorAdd Cx a b) ≪≫
    (Functor.associator _ _ _).symm) fun f => by ext; simp
  assoc_hom_app a b c M := by
    ext p
    simp [shiftFunctorAdd_assoc_hom_app, shiftFunctorAdd', eqToHom_app]
  zero_add_hom_app a M := by
    ext p
    simp [shiftFunctorAdd_zero_add_hom_app, eqToHom_app]
  add_zero_hom_app a M := by
    ext p
    simp [shiftFunctorAdd_add_zero_hom_app, eqToHom_app]

lemma isZero_X {K : Cx} (h : IsZero K) (i : ℤ) : IsZero (K.X i) :=
  (HomologicalComplex.eval V _ i).map_isZero h

lemma subsingleton_of_isZero {M : V} (h : IsZero M) : Subsingleton M :=
  ModuleCat.isZero_iff_subsingleton.1 h

/-- `(f_!M)_y = ⊕_{f x = y} M_x` at the closed points, `(f_!M)_∗ = M_∗`: the pointwise left
Kan extension of `M` along the cone map of `f` (the left adjoint of `f^*`). -/
def pushObj {X Y : Type} (f : X → Y) (M : Sh X) : Sh Y where
  obj p := match p with
    | cl y => ∐ fun x : {x : X // f x = y} => M.obj (cl x.1)
    | gen => M.obj gen
  map {p q} h := match p, q, h with
    | cl _, cl _, h => eqToHom (by rw [eq_of_pt_le_pt (leOfHom h)])
    | cl _, gen, _ => Sigma.desc fun x => M.map (homOfLE (pt_le_gen x.1))
    | gen, gen, _ => 𝟙 _
    | gen, cl _, h => (not_gen_le_pt _ (leOfHom h)).elim
  map_id p := by cases p <;> rfl
  map_comp := by
    rintro (a | _) (b | _) (c | _) g h
    · obtain rfl := eq_of_pt_le_pt (leOfHom g)
      obtain rfl := eq_of_pt_le_pt (leOfHom h)
      simp
    · obtain rfl := eq_of_pt_le_pt (leOfHom g)
      simp
    · exact (not_gen_le_pt _ (leOfHom h)).elim
    · simp
    · exact (not_gen_le_pt _ (leOfHom g)).elim
    · exact (not_gen_le_pt _ (leOfHom g)).elim
    · exact (not_gen_le_pt _ (leOfHom h)).elim
    · simp

/-- `f_!` on morphisms. -/
def pushMap {X Y : Type} (f : X → Y) {M N : Sh X} (α : M ⟶ N) :
    pushObj f M ⟶ pushObj f N where
  app p := match p with
    | cl _ => Limits.Sigma.map fun x => α.app (cl x.1)
    | gen => α.app gen
  naturality := by
    rintro (a | _) (b | _) g
    · obtain rfl := eq_of_pt_le_pt (leOfHom g)
      simp [pushObj]
    · refine Sigma.hom_ext _ _ fun x => ?_
      simp [pushObj]
    · exact (not_gen_le_pt _ (leOfHom g)).elim
    · simp [pushObj]

/-- The direct image `f_!`. -/
def push {X Y : Type} (f : X → Y) : Sh X ⥤ Sh Y where
  obj := pushObj f
  map := pushMap f
  map_id M := by
    ext (y | _) : 2
    · exact Sigma.hom_ext _ _ fun x => by
        simp only [pushMap, NatTrans.id_app]
        erw [Limits.Sigma.ι_map]
        rfl
    · rfl
  map_comp α β := by
    ext (y | _) : 2
    · exact Sigma.hom_ext _ _ fun x => by
        simp only [pushMap, NatTrans.comp_app]
        erw [Limits.Sigma.ι_map, Limits.Sigma.ι_map_assoc, Limits.Sigma.ι_map, Category.assoc]
    · rfl

/-- `(𝟙_! M)_y = ⊕_{x = y} M_x ≅ M_y`. -/
def pushIdIso {X : Type} (M : Sh X) (y : X) :
    ∐ (fun x : {x : X // x = y} => M.obj (cl x.1)) ≅ M.obj (cl y) where
  hom := Sigma.desc fun x => eqToHom (by rw [x.2])
  inv := Sigma.ι (fun x : {x : X // x = y} => M.obj (cl x.1)) ⟨y, rfl⟩
  hom_inv_id := by
    refine Sigma.hom_ext _ _ fun ⟨x, hx⟩ => ?_
    subst hx
    simp
  inv_hom_id := by simp

/-- The two cone functors agree objectwise, hence are isomorphic (the cone is thin). -/
def coneIso {X Y : Type} (F G : ConePt X ⥤ ConePt Y) (h : ∀ p, F.obj p = G.obj p) : F ≅ G :=
  NatIso.ofComponents (fun p => eqToIso (h p)) fun _ => Subsingleton.elim _ _

/-- `𝟙_! ≅ 𝟭`. -/
def pushIdNatIso (X : Type) : push (fun x : X => x) ≅ 𝟭 (Sh X) :=
  NatIso.ofComponents (fun M => NatIso.ofComponents (fun p => match p with
      | cl y => pushIdIso M y
      | gen => Iso.refl _) (by
        rintro (a | _) (b | _) g
        · obtain rfl := eq_of_pt_le_pt (leOfHom g)
          refine Sigma.hom_ext _ _ fun ⟨x, hx⟩ => ?_
          subst hx
          simp only [push, pushObj, pushIdIso, Subsingleton.elim g (𝟙 _),
            CategoryTheory.Functor.map_id]
          simp
        · refine Sigma.hom_ext _ _ fun ⟨x, hx⟩ => ?_
          subst hx
          simp only [push, pushObj, pushIdIso, Sigma.ι_desc, Sigma.ι_desc_assoc, eqToHom_refl,
            Category.id_comp, Category.comp_id, Iso.refl_hom]
          congr 1
        · exact (not_gen_le_pt _ (leOfHom g)).elim
        · simp [push, pushObj, Subsingleton.elim g (𝟙 _)])) (by
      intro M N α
      ext (y | _) : 2
      · refine Sigma.hom_ext _ _ fun ⟨x, hx⟩ => ?_
        subst hx
        simp only [push, pushMap, pushIdIso, NatTrans.comp_app, Functor.id_map]
        erw [Limits.Sigma.ι_map_assoc, Sigma.ι_desc, Sigma.ι_desc_assoc]
        simp
      · exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- The cone model of a sheaf formalism with `!`-pushforward: to each space `X` it assigns the
category `Sh X` of complexes of sheaves of `ℚ`-vector spaces, with its monoidal structure and
shift, pullback by precomposition with the cone functor, and `!`-pushforward. -/
abbrev coneModel : ShriekSheafFormalism.{1} (Type) where
  D X := Sh X
  monoidal X := inferInstanceAs (MonoidalCategory (Sh X))
  hasShift X := hasShiftMk _ _ (coneShift X)
  pull f := (Functor.whiskeringLeft _ _ Cx).obj (coneFunctor fun x => f x)
  pushShriek f := push fun x => f x
  pullId X := (Functor.whiskeringLeft _ _ Cx).mapIso
      (coneIso _ (𝟭 _) fun p => by cases p <;> rfl) ≪≫ Functor.whiskeringLeftObjIdIso
  pullComp f g := (Functor.whiskeringLeft _ _ Cx).mapIso
      (coneIso _ (coneFunctor (fun x => f x) ⋙ coneFunctor fun y => g y)
        fun p => by cases p <;> rfl) ≪≫ Functor.whiskeringLeftObjCompIso _ _
  pushShriekId X := pushIdNatIso X

/-- The middle-perversity heart of `D(X ∪ {∗})` (`∗` of dimension `1`, the closed points of
dimension `0`), on complexes of amplitude `[-1, 0]`: `H^0(K_∗) = 0` (support at `∗`) and
`H^{-1}(K_x) → H^{-1}(K_∗)` injective at every closed point `x` (cosupport at `x`:
`H^{-1}(i_x^! K) = 0`); the remaining support and cosupport conditions hold by amplitude. -/
def perverse (X : Type) : ObjectProperty (coneModel.D X) := fun K =>
  (∀ (p : ConePt X) (i : ℤ), i ≠ -1 → i ≠ 0 → IsZero (((K : Sh X).obj p).X i)) ∧
    Function.Surjective (((K : Sh X).obj gen).d (-1) 0).hom ∧
    ∀ (x : X) (v : ((K : Sh X).obj (cl x)).X (-1)),
      (((K : Sh X).obj (cl x)).d (-1) 0).hom v = 0 →
      (((K : Sh X).map (homOfLE (pt_le_gen x))).f (-1)).hom v = 0 → v = 0

/-- `ℚ[1]`, the unit complex shifted to degree `-1`. -/
abbrev unitShift : Cx := (shiftFunctor Cx (1 : ℤ)).obj (𝟙_ Cx)

lemma isZero_unitShift_X (i : ℤ) (hi : i ≠ -1) : IsZero (unitShift.X i) :=
  HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (𝟙_ V) (i + 1) (by omega)

/-- The constant sheaf `ℚ_X[1]` on the cone. -/
abbrev constShift (X : Type) : coneModel.D X := (Functor.const (ConePt X)).obj unitShift

lemma perverse_constShift (X : Type) : perverse X (constShift X) := by
  refine ⟨fun p i h₁ _ => isZero_unitShift_X i h₁, fun y => ?_, fun x v _ hv => ?_⟩
  · have := subsingleton_of_isZero (isZero_unitShift_X 0 (by decide))
    exact ⟨0, Subsingleton.elim (α := unitShift.X 0) _ _⟩
  · exact hv

/-- The stalk of `K` at the closed point `x`, as a complex on the cone over a point, vanishes
only if `K_x` and `K_∗` do. -/
lemma isZero_of_isZero_stalk {X : Type} (K : coneModel.D X) (x : X)
    (h : IsZero ((coneModel.pull (TypeCat.ofHom fun _ : PUnit.{1} => x)).obj K)) :
    IsZero ((K : Sh X).obj (cl x)) ∧ IsZero ((K : Sh X).obj gen) :=
  ⟨(Functor.isZero_iff _).1 h (cl PUnit.unit), (Functor.isZero_iff _).1 h gen⟩

/-- `IC` of `Z = X = {0, 1}` extending `ℚ[1]` from the open `U = {0}` (with the generic point):
the constant sheaf `ℚ_X[1]`, whose stalk at the boundary point `1 ∈ Z \ U` is `ℚ[1] ≠ 0`
(it is neither `j_!` nor extension by zero). -/
def coneIC : coneModel.IntersectionComplex (perverse (Fin 2)) Set.univ {0} 1 where
  obj := constShift (Fin 2)
  perv_obj := perverse_constShift (Fin 2)
  restrictIso := NatIso.ofComponents (fun _ => Iso.refl _) fun _ => by
    change 𝟙 unitShift ≫ 𝟙 unitShift =
      𝟙 unitShift ≫ (shiftFunctor Cx (1 : ℤ)).map (𝟙 _)
    simp
  isZero_stalk x hx := (hx (Set.mem_univ x)).elim
  isZero_of_mono A f hm hA := by
    obtain ⟨-, hg⟩ := isZero_of_isZero_stalk _ 0 (hA 0 rfl)
    have hf : f = 0 := by
      refine ObjectProperty.hom_ext _ (show f.hom = 0 from NatTrans.ext (funext fun p => ?_))
      rw [NatTrans.app_zero]
      cases p with
      | gen => exact hg.eq_of_src _ _
      | cl x =>
        have := f.hom.naturality (homOfLE (pt_le_gen x))
        calc f.hom.app (cl x) = f.hom.app (cl x) ≫ 𝟙 unitShift := (Category.comp_id _).symm
          _ = _ := this.symm
          _ = 0 := by rw [hg.eq_of_src (f.hom.app gen) 0, Limits.comp_zero]
    rw [hf] at hm
    exact IsZero.of_mono_zero A
      (⟨constShift (Fin 2), perverse_constShift _⟩ : (perverse (Fin 2)).FullSubcategory)
  isZero_of_epi A f he hA := by
    obtain ⟨-, hg⟩ := isZero_of_isZero_stalk _ 0 (hA 0 rfl)
    have hf : f = 0 := by
      refine ObjectProperty.hom_ext _ (show f.hom = 0 from NatTrans.ext (funext fun p => ?_))
      rw [NatTrans.app_zero]
      cases p with
      | gen => exact hg.eq_of_tgt _ _
      | cl x =>
        refine HomologicalComplex.hom_ext _ _ fun i => ?_
        rw [HomologicalComplex.zero_f]
        by_cases hi : i = -1
        · subst hi
          refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
          rw [ModuleCat.hom_zero, LinearMap.zero_apply]
          apply A.property.2.2 x
          · have hc := (f.hom.app (cl x)).comm (-1) 0
            rw [(isZero_unitShift_X 0 (by decide)).eq_of_src ((f.hom.app (cl x)).f 0) 0,
              Limits.comp_zero] at hc
            exact congrArg (fun g => g.hom v) hc
          · have := subsingleton_of_isZero (isZero_X hg (-1))
            exact Subsingleton.elim _ _
        · exact (isZero_unitShift_X i hi).eq_of_src _ _
    rw [hf] at he
    exact IsZero.of_epi_zero
      (⟨constShift (Fin 2), perverse_constShift _⟩ : (perverse (Fin 2)).FullSubcategory) A

/-- The stalk of `coneIC` at the boundary point `1 ∈ Z \ U` is nonzero. -/
theorem coneIC_not_isZero_stalk_one :
    ¬ IsZero ((coneModel.pull (TypeCat.ofHom fun _ : PUnit.{1} => (1 : Fin 2))).obj
      coneIC.obj) := fun h => by
  have h1 := isZero_X (isZero_of_isZero_stalk _ 1 h).1 (-1)
  have e : unitShift.X (-1) ≅ ModuleCat.of ℚ ℚ :=
    HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ V)
  have := subsingleton_of_isZero (e.isZero_iff.1 h1)
  exact zero_ne_one (Subsingleton.elim (0 : ℚ) 1)

/-- The unshifted constant sheaf `ℚ_X` is not perverse (`H^0(ℚ_∗) ≠ 0`). -/
theorem not_perverse_const :
    ¬ perverse (Fin 2) ((Functor.const (ConePt (Fin 2))).obj (𝟙_ Cx)) := fun h => by
  obtain ⟨v, hv⟩ := h.2.1 ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
    (𝟙_ V)).inv.hom (1 : ℚ))
  have hz : IsZero ((𝟙_ Cx).X (-1)) :=
    HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (𝟙_ V) (-1) (by decide)
  have := subsingleton_of_isZero hz
  rw [Subsingleton.elim (α := (𝟙_ Cx).X (-1)) v 0, map_zero] at hv
  have := congrArg (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ V)).hom.hom hv
  simp only [map_zero, ← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply] at this
  exact zero_ne_one (α := ℚ) this

end ConeModel

end ConeSection

section CapModel

open Simplicial

/-- A path in `ℝ/ℤ` that is constant has winding number `0`. -/
lemma winding_const (f : C(stdSimplex ℝ (Fin 2), Circ))
    (hf : ∀ t, f t = f (stdSimplex.vertex 0)) : winding f = 0 := by
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (f (stdSimplex.vertex 0))
  rw [winding_eq f (ContinuousMap.const _ r) fun t => (hr.trans (hf t).symm)]
  simp

/-- The winding number of a singular `1`-simplex of `ℝ⁺ ≃ₜ ℝ/ℤ` across `0`. -/
def windOf (σ : (toSSet.obj circ) _⦋1⦌) : ℤ :=
  winding ((circEquiv : C(OnePoint ℝ, Circ)).comp (circ.toSSetObjEquiv _ σ))

lemma windOf_degenerate (σ : (toSSet.obj circ) _⦋1⦌) (hσ : σ ∈ (toSSet.obj circ).degenerate 1) :
    windOf σ = 0 := by
  rw [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at hσ
  obtain ⟨i, x, rfl⟩ := hσ
  refine winding_const _ fun t => ?_
  change circEquiv (circ.toSSetObjEquiv _ x (stdSimplex.map (SimplexCategory.σ i) t)) =
    circEquiv (circ.toSSetObjEquiv _ x (stdSimplex.map (SimplexCategory.σ i) _))
  exact congrArg (fun z => circEquiv (circ.toSSetObjEquiv _ x z))
    ((stdSimplex_zero_eq _).trans (stdSimplex_zero_eq _).symm)

lemma chain_degenerate {X : TopCat.{0}} {n : ℕ} (σ : (toSSet.obj X) _⦋n⦌)
    (hσ : σ ∈ (toSSet.obj X).degenerate n) : normalizedSimplexChain ℤ X σ = 0 := by
  rw [ZeroChains.chain_def, SSet.ιNormalizedChainComplex_eq_zero _ _ hσ, ModuleCat.hom_zero,
    LinearMap.zero_apply]
  exact map_zero _

/-- The winding cochain `W : C_1(ℝ⁺; ℤ) → ℤ`. -/
def windHom : (normalizedSingularChains ℤ circ).X ((1 : ℕ) : ℤ) ⟶ ModuleCat.of ℤ ℤ :=
  chainsDesc 1 (ModuleCat.of ℤ ℤ) windOf

lemma windHom_chain (σ : (toSSet.obj circ) _⦋1⦌) :
    (windHom).hom (normalizedSimplexChain ℤ circ σ) = windOf σ := by
  by_cases hσ : σ ∈ (toSSet.obj circ).nonDegenerate 1
  · exact chainsDesc_chain _ σ hσ
  · rw [← SSet.mem_degenerate_iff_notMem_nonDegenerate] at hσ
    rw [chain_degenerate σ hσ, windOf_degenerate σ hσ, map_zero]

lemma windOf_δ (τ : (toSSet.obj circ) _⦋2⦌) (L : C(stdSimplex ℝ (Fin 3), ℝ))
    (hL : ∀ t, ((L t : ℝ) : Circ) = circEquiv (circ.toSSetObjEquiv _ τ t)) (i : Fin 3) :
    windOf ((toSSet.obj circ).δ i τ) =
      ⌊L (stdSimplex.vertex (i.succAbove 1))⌋ - ⌊L (stdSimplex.vertex (i.succAbove 0))⌋ := by
  have := winding_eq ((circEquiv : C(OnePoint ℝ, Circ)).comp
    (circ.toSSetObjEquiv _ ((toSSet.obj circ).δ i τ)))
    (L.comp ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map _⟩) (fun t => hL _)
  rw [windOf, this]
  simp [stdSimplex.map_vertex]

lemma windHom_d (b : (normalizedSingularChains ℤ circ).X ((1 + 1 : ℕ) : ℤ)) :
    (windHom).hom (((normalizedSingularChains ℤ circ).d ((1 + 1 : ℕ) : ℤ)
      ((1 : ℕ) : ℤ)).hom b) = 0 := by
  have : (normalizedSingularChains ℤ circ).d ((1 + 1 : ℕ) : ℤ) ((1 : ℕ) : ℤ) ≫ windHom =
      0 := ZeroChains.chains_hom_ext (n := 1 + 1) fun τ _ => by
    rw [ModuleCat.comp_apply, ZeroChains.chain_d, map_sum]
    obtain ⟨L, hL⟩ := exists_lift ((circEquiv : C(OnePoint ℝ, Circ)).comp
      (circ.toSSetObjEquiv _ τ))
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
    simp only [map_zsmul]
    erw [windHom_chain, windHom_chain, windHom_chain]
    rw [windOf_δ τ L (fun t => hL t), windOf_δ τ L (fun t => hL t),
      windOf_δ τ L (fun t => hL t)]
    simp [Fin.succAbove]
  exact congrArg (fun φ => φ.hom b) this

/-- The point `0 ∈ ℝ ⊆ ℝ⁺`. -/
abbrev circZero : OnePoint ℝ := ((0 : ℝ) : OnePoint ℝ)

lemma circEquiv_eq_zero {v : OnePoint ℝ} (h : circEquiv v = ((0 : ℝ) : Circ)) : v = circZero :=
  circEquiv.injective (h.trans (by rw [circEquiv_coe, atn_zero]))

section Wind

variable {B : Set circ} (hB : circZero ∉ B)
include hB

lemma incl_windHom :
    ((normalizedSingularChainFunctor ℤ).map (pair circ B).hom).f ((1 : ℕ) : ℤ) ≫ windHom = 0 :=
  ZeroChains.chains_hom_ext (X := (pair circ B).left) (n := 1) fun σ _ => by
    change windHom.hom ((((normalizedSingularChainFunctor ℤ).map (pair circ B).hom).f
      ((1 : ℕ) : ℤ)).hom (normalizedSimplexChain ℤ _ σ)) = 0
    erw [ZeroChains.chain_map, windHom_chain]
    refine winding_eq_zero _ fun t ht => hB ?_
    have := circEquiv_eq_zero ht
    rw [← this]
    exact ((pair circ B).left.toSSetObjEquiv _ σ t).2

/-- The winding number on `C_1(ℝ⁺, B)`, `0 ∉ B`. -/
def windRel : (relativeSingularChains ℤ (pair circ B)).X 1 ⟶ ModuleCat.of ℤ ℤ :=
  (CokernelCofork.IsColimit.desc' (projIsColimitB B 1) windHom (incl_windHom hB)).1

lemma proj_windRel :
    (cokernel.π ((normalizedSingularChainFunctor ℤ).map (pair circ B).hom)).f 1 ≫ windRel hB =
      windHom :=
  (CokernelCofork.IsColimit.desc' (projIsColimitB B 1) windHom (incl_windHom hB)).2

lemma d_windRel : (relativeSingularChains ℤ (pair circ B)).d 2 1 ≫ windRel hB = 0 := by
  have : Epi ((cokernel.π ((normalizedSingularChainFunctor ℤ).map (pair circ B).hom)).f 2) :=
    epi_of_isColimit_cofork (projIsColimitB B 2)
  suffices (cokernel.π ((normalizedSingularChainFunctor ℤ).map (pair circ B).hom)).f 2 ≫
      (relativeSingularChains ℤ (pair circ B)).d 2 1 ≫ windRel hB = 0 from
    (cancel_epi ((cokernel.π ((normalizedSingularChainFunctor ℤ).map (pair circ B).hom)).f 2)).1
      (this.trans comp_zero.symm)
  erw [← Category.assoc, (cokernel.π ((normalizedSingularChainFunctor ℤ).map
    (pair circ B).hom)).comm 2 1, Category.assoc, proj_windRel]
  ext b
  exact windHom_d b

/-- The winding number `H_1(ℝ⁺, B; ℤ) → ℤ`, `0 ∉ B`. -/
def windH : (relativeSingularHomologyFunctor ℤ ((1 : ℕ) : ℤ)).obj (pair circ B) →ₗ[ℤ] ℤ :=
  (CokernelCofork.IsColimit.desc' ((relativeSingularChains ℤ (pair circ B)).homologyIsCokernel 2 1
    (by rw [ChainComplex.prev]; norm_num)) ((relativeSingularChains ℤ (pair circ B)).iCycles 1 ≫
      windRel hB)
    (by rw [← Category.assoc, HomologicalComplex.toCycles_i, d_windRel hB])).1.hom

lemma windH_apply {x : (normalizedSingularChains ℤ circ).X ((1 : ℕ) : ℤ)}
    {c : (relativeSingularHomologyFunctor ℤ ((1 : ℕ) : ℤ)).obj (pair circ B)}
    (h : IsCycleOfClass (prB B ((1 : ℕ) : ℤ) x) c) : windH hB c = windHom.hom x := by
  obtain ⟨y, hy, rfl⟩ := h
  have e := (CokernelCofork.IsColimit.desc' ((relativeSingularChains ℤ
    (pair circ B)).homologyIsCokernel 2 1 (by rw [ChainComplex.prev]; norm_num))
    ((relativeSingularChains ℤ (pair circ B)).iCycles 1 ≫ windRel hB)
    (by rw [← Category.assoc, HomologicalComplex.toCycles_i, d_windRel hB])).2
  have e1 := congrArg (fun φ => φ.hom y) e
  refine e1.trans ?_
  change (windRel hB).hom (((relativeSingularChains ℤ (pair circ B)).iCycles 1).hom y) = _
  erw [hy]
  exact congrArg (fun φ => φ.hom x) (proj_windRel hB)

end Wind

/-- `ρ : ℝ → ℝ⁺`, `s ↦ circEquiv⁻¹ [s]` (`ρ(±1/2) = ∞`). -/
def rhoTop : line ⟶ circ :=
  ofHom ⟨fun s => circEquiv.symm (s : Circ), circEquiv.symm.continuous.comp
    (AddCircle.continuous_mk' 1)⟩

/-- The inclusion `ℝ ⊆ ℝ⁺`. -/
def iotaTop : line ⟶ circ := ofHom ⟨((↑) : ℝ → OnePoint ℝ), OnePoint.continuous_coe⟩

/-- `atn : ℝ → ℝ`, `x ↦ arctan x / π`. -/
def atnTop : line ⟶ line := ofHom ⟨atn, continuous_atn⟩

lemma atnTop_rhoTop : atnTop ≫ rhoTop = iotaTop := by
  ext x
  change circEquiv.symm ((atn x : ℝ) : Circ) = (x : OnePoint ℝ)
  rw [Homeomorph.symm_apply_eq, circEquiv_coe]

/-- The chain map `C_k(X) → C_k(Y)` of `φ` as a linear map. -/
abbrev chMap {X Y : TopCat.{0}} (φ : X ⟶ Y) (k : ℤ) :
    (normalizedSingularChains ℤ X).X k →ₗ[ℤ] (normalizedSingularChains ℤ Y).X k :=
  (((normalizedSingularChainFunctor ℤ).map φ).f k).hom

/-- The Borel–Moore fundamental chain `μ = ρ ∘ [-1/2, 1/2]` of `ℝ⁺`. -/
def muChain : (normalizedSingularChains ℤ circ).X 1 :=
  chMap rhoTop 1 (seg (-(1 / 2)) (1 / 2))

lemma map_d {X Y : TopCat.{0}} (φ : X ⟶ Y) (k l : ℤ)
    (x : (normalizedSingularChains ℤ X).X k) :
    chMap φ l (((normalizedSingularChains ℤ X).d k l).hom x) =
    ((normalizedSingularChains ℤ Y).d k l).hom (chMap φ k x) :=
  (congrArg (fun ψ => ψ.hom x) (((normalizedSingularChainFunctor ℤ).map φ).comm k l)).symm

lemma prB_d {X : TopCat.{0}} (B : Set X) (k l : ℤ) (x : (normalizedSingularChains ℤ X).X k) :
    prB B l (((normalizedSingularChains ℤ X).d k l).hom x) =
      ((relativeSingularChains ℤ (pair X B)).d k l).hom (prB B k x) :=
  (congrArg (fun ψ => ψ.hom x)
    ((cokernel.π ((normalizedSingularChainFunctor ℤ).map (pair X B).hom)).comm k l)).symm

lemma map_pt (φ : line ⟶ line) (a : ℝ) :
    chMap φ 0 (pt a) = pt (φ a) := by
  erw [ZeroChains.chain_map]
  congr 1
  rw [eq_aff_zero ((toSSet.map φ).app _ (aff ![a]))]
  congr 2
  change φ (line.toSSetObjEquiv _ (aff ![a]) _) = _
  rw [aff_apply]
  simp

lemma rho_mem {B : Set circ} (hinf : (OnePoint.infty : OnePoint ℝ) ∈ B) {s : ℝ}
    (hs1 : -(1 / 2) ≤ s) (hs2 : s ≤ 1 / 2) (P : ℝ → Prop) (hP : ∀ x, P (atn x) → (x : circ) ∈ B)
    (hPs : P s) : circEquiv.symm (s : Circ) ∈ B := by
  generalize hv : circEquiv.symm (s : Circ) = v
  induction v using OnePoint.rec with
  | infty => exact hinf
  | coe x =>
    have h1 : circEquiv (x : OnePoint ℝ) = (s : Circ) := by rw [← hv]; simp
    rw [circEquiv_coe] at h1
    obtain ⟨n, hn⟩ := circ_coe_eq_coe.1 h1.symm
    have := lt_atn x
    have := atn_lt x
    have hn0 : n = 0 := by
      have h3 : (n : ℝ) < 1 := by linarith
      have h4 : (-1 : ℝ) < n := by linarith
      have : n < 1 := by exact_mod_cast h3
      have : -1 < n := by exact_mod_cast h4
      omega
    subst hn0
    simp only [Int.cast_zero, add_zero] at hn
    exact hP x (hn ▸ hPs)

lemma rho_seg_zero {B : Set circ} (hinf : (OnePoint.infty : OnePoint ℝ) ∈ B) {a b : ℝ}
    (ha : -(1 / 2) ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / 2) (P : ℝ → Prop)
    (hP : ∀ x, P (atn x) → (x : circ) ∈ B) (hPs : ∀ s, a ≤ s → s ≤ b → P s) :
    prB B 1 (chMap rhoTop 1 (seg a b)) = 0 := by
  erw [ZeroChains.chain_map]
  refine prB_chain_eq_zero _ fun t => ?_
  have hm := aff_mem_segment a b t
  rw [segment_eq_Icc hab] at hm
  exact rho_mem hinf (ha.trans hm.1) (hm.2.trans hb) P hP (hPs _ hm.1 hm.2)

/-- The subdivision: `μ - [p, q]` is a boundary of `C_*(ℝ⁺, B)` when `B` contains `∞` and the
points of `ℝ` outside `(p, q)`. -/
lemma mu_sub_seg {B : Set circ} (hinf : (OnePoint.infty : OnePoint ℝ) ∈ B) {p q : ℝ} (hpq : p < q)
    (hout : ∀ x : ℝ, (x ≤ p ∨ q ≤ x) → (x : circ) ∈ B) :
    ∃ b, prB B 1 muChain -
      prB B 1 (chMap iotaTop 1 (seg p q)) =
      ((relativeSingularChains ℤ (pair circ B)).d 2 1).hom b := by
  have htp := lt_atn p
  have htq := atn_lt q
  have hpq' := atn_strictMono hpq
  obtain ⟨b0, hb0⟩ := line_cycle_boundary
    (seg (atn p) (atn q) - (chMap atnTop 1 (seg p q) :
      (normalizedSingularChains ℤ line).X 1))
    (by
      rw [map_sub, d_seg, ← map_d atnTop 1 0, d_seg, map_sub, map_pt, map_pt]
      exact sub_self _)
  refine ⟨prB B 2 (chMap rhoTop 2
    (b0 - tri (-(1 / 2)) (atn p) (1 / 2) - tri (atn p) (atn q) (1 / 2))), ?_⟩
  have e1 := rho_seg_zero hinf (a := -(1 / 2)) (b := atn p) le_rfl htp.le (by linarith)
    (fun s => s ≤ atn p) (fun x hx => hout x (Or.inl (atn_strictMono.le_iff_le.1 hx)))
    (fun s _ h => h)
  have e2 := rho_seg_zero hinf (a := atn q) (b := 1 / 2) (by linarith) htq.le le_rfl
    (fun s => atn q ≤ s) (fun x hx => hout x (Or.inr (atn_strictMono.le_iff_le.1 hx)))
    (fun s h _ => h)
  have hι : chMap iotaTop 1 (seg p q) =
      chMap rhoTop 1
        (chMap atnTop 1 (seg p q)) := by
    rw [← atnTop_rhoTop]
    change (((normalizedSingularChainFunctor ℤ).map (atnTop ≫ rhoTop)).f 1).hom _ = _
    rw [Functor.map_comp]
    rfl
  have key : seg (-(1 / 2)) (1 / 2) - chMap atnTop 1 (seg p q) =
      seg (-(1 / 2)) (atn p) + seg (atn q) (1 / 2) +
        ((normalizedSingularChains ℤ line).d 2 1).hom
          (b0 - tri (-(1 / 2)) (atn p) (1 / 2) - tri (atn p) (atn q) (1 / 2)) := by
    rw [map_sub, map_sub, d_tri, d_tri, hb0]
    abel
  erw [← prB_d, ← map_d]
  rw [hι, muChain, ← map_sub (prB B 1), ← map_sub (chMap rhoTop 1), key, map_add, map_add,
    map_add, map_add, e1, e2, zero_add, zero_add]

lemma rho_half : circEquiv.symm (((1 / 2 : ℝ)) : Circ) = circEquiv.symm ((-(1 / 2) : ℝ) : Circ) :=
  congrArg _ (circ_coe_eq_coe.2 ⟨-1, by norm_num⟩)

lemma chMap_rho_pt (a : ℝ) : chMap rhoTop 0 (pt a) =
    normalizedSimplexChain ℤ circ ((circ.toSSetObjEquiv _).symm
      (ContinuousMap.const _ (circEquiv.symm (a : Circ)))) := by
  erw [ZeroChains.chain_map]
  congr 1
  apply (circ.toSSetObjEquiv _).injective
  ext t
  rw [Equiv.apply_symm_apply]
  change circEquiv.symm ((line.toSSetObjEquiv _ (aff ![a]) t : ℝ) : Circ) = _
  rw [aff_apply, stdSimplex_zero_eq t]
  simp

lemma d_muChain : ((normalizedSingularChains ℤ circ).d 1 0).hom muChain = 0 := by
  rw [muChain, ← map_d, d_seg, map_sub, chMap_rho_pt, chMap_rho_pt, rho_half, sub_self]

/-- `∞ ∈ ℝ⁺` as the base set. -/
abbrev infSet : Set circ := {OnePoint.infty}

lemma exists_fundClass : ∃ c : (relativeSingularHomologyFunctor ℤ ((1 : ℕ) : ℤ)).obj
    (pair circ infSet), IsCycleOfClass (prB infSet 1 muChain) c :=
  exists_isCycleOfClass (C := relativeSingularChains ℤ (pair circ infSet)) _
    ((prB_d infSet 1 0 muChain).symm.trans ((congrArg (prB infSet _) d_muChain).trans
      (map_zero _)))

/-- The Borel–Moore fundamental class `[μ] ∈ H_1(ℝ⁺, ∞; ℤ)`. -/
def fundClassR : (relativeSingularHomologyFunctor ℤ ((1 : ℕ) : ℤ)).obj (pair circ infSet) :=
  exists_fundClass.choose

lemma isCycleOfClass_fundClassR : IsCycleOfClass (prB infSet 1 muChain) fundClassR :=
  exists_fundClass.choose_spec

lemma isCycleOfClass_clsO {O : Set line} (c : (normalizedSingularChains ℤ line).X 1)
    (hc : pr O 0 (((normalizedSingularChains ℤ line).d 1 0).hom c) = 0) :
    IsCycleOfClass (prB O 1 c) (clsO c hc) :=
  ⟨cycO c hc, iCycles_cycO c hc, rfl⟩

lemma isCycleOfClass_restrict_fundClassR {B : Set circ} (h : infSet ⊆ B) :
    IsCycleOfClass (prB B 1 muChain)
      (((relativeSingularHomologyFunctor ℤ ((1 : ℕ) : ℤ)).map (pairRestrict circ h)).hom
        fundClassR) := by
  have := isCycleOfClass_relMap (pairRestrict circ h) isCycleOfClass_fundClassR
  have e : (((normalizedSingularChainFunctor ℤ).map (pairRestrict circ h).right).f 1).hom
      muChain = muChain := by
    erw [CategoryTheory.Functor.map_id]
    rfl
  rw [e] at this
  exact this

/-- The local class of `U = (a - 1, a + 1)` is represented on `(ℝ⁺, ℝ⁺ - U)` by `μ`. -/
lemma isCycleOfClass_muChain_cls (U : Opens line) (hU : U ∈ lineCover) :
    IsCycleOfClass (prB (((↑) : line → OnePoint line) '' (U : Set line))ᶜ 1 muChain)
      (((relativeSingularHomologyFunctor ℤ ((1 : ℕ) : ℤ)).map
        (onePointOpenPairMap line U)).hom (lineCls U hU)) := by
  have ha := hU.choose_spec
  have h1 := isCycleOfClass_relMap (onePointOpenPairMap line U)
    (isCycleOfClass_clsO (O := (U : Set line)ᶜ) (seg _ _) (hseg (left_notMem hU) (right_notMem hU)))
  obtain ⟨b, hb⟩ := mu_sub_seg (B := (((↑) : line → OnePoint line) '' (U : Set line))ᶜ)
    (fun ⟨a, _, h⟩ => OnePoint.coe_ne_infty a h) (p := hU.choose - 1) (q := hU.choose + 1)
    (by linarith) (fun x hx => by
      rintro ⟨y, hy, hyx⟩
      obtain rfl := OnePoint.coe_injective hyx
      rw [← ha, mem_unitBall] at hy
      rcases hx with hx | hx <;> linarith [hy.1, hy.2])
  exact isCycleOfClass_of_sub h1 b hb

/-- The identity transition `H^BM_{1-i}(ℝ) → H^BM_{1-i}(ℝ)`. -/
def realTrans (R : Type) [CommRing R] (i m m' : ℕ) (hm : m + i = 1) (hm' : m' + i = 1) :
    onePointBorelMoore R (TopCat.of ℝ) m' ⟶ onePointBorelMoore R (TopCat.of ℝ) m :=
  eqToHom (by rw [show m' = m by omega])

/-- The compatible families of classes of codimension `i` on the constant stages `ℝ`. -/
def realCompat (R : Type) [CommRing R] (i : ℕ) :
    Submodule R (∀ q : {p : ℕ × ℕ // p.2 + i = 1}, onePointBorelMoore R (TopCat.of ℝ) q.1.2) where
  carrier := {x | ∀ (n n' : ℕ) (_ : n ≤ n') (m m' : ℕ) (hm : m + i = 1) (hm' : m' + i = 1),
    (realTrans R i m m' hm hm').hom (x ⟨(n', m'), hm'⟩) = x ⟨(n, m), hm⟩}
  add_mem' {x y} hx hy n n' h m m' hm hm' :=
    (map_add (realTrans R i m m' hm hm').hom (x ⟨(n', m'), hm'⟩) (y ⟨(n', m'), hm'⟩)).trans
      (congrArg₂ (· + ·) (hx n n' h m m' hm hm') (hy n n' h m m' hm hm'))
  zero_mem' _ _ _ m m' hm hm' := map_zero (realTrans R i m m' hm hm').hom
  smul_mem' r x hx n n' h m m' hm hm' :=
    (map_smul (realTrans R i m m' hm hm').hom r (x ⟨(n', m'), hm'⟩)).trans
      (congrArg (r • ·) (hx n n' h m m' hm hm'))

/-- The complement of `0` in `ℝ⁺`. -/
abbrev zeroCompl : Set circ := (((↑) : line → OnePoint line) '' {0})ᶜ

lemma circZero_notMem_zeroCompl : circZero ∉ zeroCompl := fun h => h ⟨0, rfl, rfl⟩

lemma infSet_subset_zeroCompl : infSet ⊆ zeroCompl :=
  Set.singleton_subset_iff.2 fun ⟨a, _, ha⟩ => OnePoint.coe_ne_infty a ha

/-- `ι_*[-1, 1]` winds once about `0`. -/
lemma windHom_iota_seg : windHom.hom (chMap iotaTop 1 (seg (-1) 1)) = 1 := by
  erw [ZeroChains.chain_map, windHom_chain]
  rw [windOf, winding_eq _ ((⟨atn, continuous_atn⟩ : C(ℝ, ℝ)).comp
    (line.toSSetObjEquiv _ (aff ![-1, 1]))) (fun t => by
      change _ = circEquiv ((line.toSSetObjEquiv _ (aff ![-1, 1]) t : ℝ) : OnePoint ℝ)
      rw [circEquiv_coe]
      rfl)]
  have h1 : ⌊(4⁻¹ : ℝ)⌋ = 0 := Int.floor_eq_iff.2 ⟨by norm_num, by norm_num⟩
  have h2 : ⌊(-4⁻¹ : ℝ)⌋ = -1 := Int.floor_eq_iff.2 ⟨by norm_num, by norm_num⟩
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  rw [aff_apply, aff_apply]
  simp [Fin.sum_univ_two, atn_one, atn_neg_one, h1, h2]

section Generic

variable {R : Type} [CommRing R]

/-- `r • x` in the homology of a complex of `R`-modules. -/
def hsmul (C : ChainComplex (ModuleCat.{0} R) ℤ) (k : ℤ) (r : R) (x : C.homology k) :
    C.homology k := r • x

/-- `(z, c) ↦ κ(z) · c`, `H_k(C) = H_l(C)` for `k = l`. -/
def smulCast {M : Type} [AddCommGroup M] [Module R M] (κ : M →ₗ[R] R)
    (C : ChainComplex (ModuleCat.{0} R) ℤ) {k l : ℤ} (h : k = l) :
    M →ₗ[R] C.homology k →ₗ[R] C.homology l :=
  κ.smulRight (ZeroChains.castHom C h).hom

lemma smulCast_apply {M : Type} [AddCommGroup M] [Module R M] (κ : M →ₗ[R] R)
    (C : ChainComplex (ModuleCat.{0} R) ℤ) {k l : ℤ} (h : k = l) (z : M) (c : C.homology k) :
    smulCast κ C h z c = hsmul C l (κ z) ((ZeroChains.castHom C h).hom c) := rfl

lemma smulCast_homologyMap {D : ChainComplex (ModuleCat.{0} R) ℤ}
    {C : ChainComplex (ModuleCat.{0} R) ℤ} (φ : D ⟶ C) {k l : ℤ} (h : k = l) (r : R)
    (c : D.homology k) :
    hsmul C l r ((ZeroChains.castHom C h).hom ((HomologicalComplex.homologyMap φ k).hom c)) =
      (HomologicalComplex.homologyMap φ l).hom (hsmul D l r ((ZeroChains.castHom D h).hom c)) := by
  rw [hsmul, hsmul, map_smul, ZeroChains.castHom_homologyMap]

lemma hsmul_one (C : ChainComplex (ModuleCat.{0} R) ℤ) (k : ℤ) (x : C.homology k) :
    hsmul C k 1 x = x := one_smul _ _

lemma hsmul_zero_left (C : ChainComplex (ModuleCat.{0} R) ℤ) (k : ℤ) (x : C.homology k) :
    hsmul C k 0 x = 0 := zero_smul _ _

/-- `r • x` in an `R`-module. -/
def csmul (M : ModuleCat.{0} R) (r : R) (x : M) : M := r • x

lemma csmul_lin {M N : ModuleCat.{0} R} (f : M →ₗ[R] N) (r : R) (x : M) :
    f (csmul M r x) = csmul N r (f x) := map_smul f r x

lemma csmul_lin_self {M : ModuleCat.{0} R} (f : M →ₗ[R] R) (r : R) (x : M) :
    f (csmul M r x) = r * f x := map_smul f r x

lemma isCycleOfClass_csmul {C : ChainComplex (ModuleCat.{0} R) ℤ} {k : ℤ} {x : C.X k}
    {c : C.homology k} (h : IsCycleOfClass x c) (r : R) :
    IsCycleOfClass (csmul _ r x) (csmul _ r c) :=
  ZeroChains.IsCycleOfClass.smul h r

end Generic

lemma hout_zeroCompl (x : ℝ) (hx : x ≤ -1 ∨ 1 ≤ x) : (x : circ) ∈ zeroCompl := by
  rintro ⟨y, hy, hyx⟩
  obtain rfl := OnePoint.coe_injective hyx
  obtain rfl : y = 0 := hy
  rcases hx with hx | hx <;> linarith

lemma isCycleOfClass_iota_seg :
    IsCycleOfClass (prB zeroCompl 1 (chMap iotaTop 1 (seg (-1) 1)))
      (((relativeSingularHomologyFunctor ℤ ((1 : ℕ) : ℤ)).map
        (pairRestrict circ infSet_subset_zeroCompl)).hom fundClassR) := by
  obtain ⟨b, hb⟩ := mu_sub_seg (B := zeroCompl) (fun ⟨a, _, h⟩ => OnePoint.coe_ne_infty a h)
    (p := -1) (q := 1) (by norm_num) hout_zeroCompl
  refine isCycleOfClass_of_sub (isCycleOfClass_restrict_fundClassR infSet_subset_zeroCompl) (-b) ?_
  rw [map_neg, ← neg_sub]
  exact congrArg Neg.neg hb

lemma windHom_muChain : windHom.hom muChain = 1 := by
  unfold muChain seg
  erw [ZeroChains.chain_map, windHom_chain]
  rw [windOf, winding_eq _ (line.toSSetObjEquiv _ (aff ![-(1 / 2), 1 / 2])) (fun t => by
      change _ = circEquiv (circEquiv.symm _)
      rw [Homeomorph.apply_symm_apply]
      rfl)]
  have h1 : ⌊(2⁻¹ : ℝ)⌋ = 0 := Int.floor_eq_iff.2 ⟨by norm_num, by norm_num⟩
  have h2 : ⌊(-2⁻¹ : ℝ)⌋ = -1 := Int.floor_eq_iff.2 ⟨by norm_num, by norm_num⟩
  rw [aff_apply, aff_apply]
  simp [Fin.sum_univ_two, h1, h2]

end CapModel

end RT.Witnesses.AlgebraicGeometry.AffineGrassmannian.IntersectionCohomology
