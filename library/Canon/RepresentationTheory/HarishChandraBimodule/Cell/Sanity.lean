import Canon.RepresentationTheory.HarishChandraBimodule.Cell
import Mathlib.Algebra.Category.ModuleCat.Subobject
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Topology.Connected.TotallyDisconnected

universe u v w x

open CategoryTheory Limits LaurentPolynomial TensorProduct

namespace CellSanity

section Filtration

variable {B W H : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
  [Ring H] [Algebra ℤ[T;T⁻¹] H] (c : Module.Basis W ℤ[T;T⁻¹] H)
  {C : Type u} [Category.{v} C] [Abelian C] (IC : W → C)

/-- `IC_x` lies in `M_{≤c}` for the cell `c` of `x`. -/
theorem ic_mem_cellFiltrationLE (x : W) : cs.cellFiltrationLE c IC x (IC x) :=
  fun _ _ hQ => hQ _ ⟨x, Relation.ReflTransGen.refl, ⟨Iso.refl _⟩⟩

/-- `IC_w` lies in `M_{<c}` when `w <LR x`. -/
theorem ic_mem_cellFiltrationLT {w x : W} (h : cs.KLTwoSidedLT c w x) :
    cs.cellFiltrationLT c IC x (IC w) :=
  fun _ _ hQ => hQ _ ⟨w, h, ⟨Iso.refl _⟩⟩

/-- For a minimal cell (nothing strictly below `x`), `M_{<c}` consists of zero objects only. -/
theorem cellFiltrationLT_le_isZero {x : W} (h : ∀ w, ¬cs.KLTwoSidedLT c w x) :
    cs.cellFiltrationLT c IC x ≤ IsZero :=
  fun _ hX => hX IsZero inferInstance fun _ ⟨w, hw, _⟩ => (h w hw).elim

/-- `M_{<c} ⊆ M_{≤c}`. -/
theorem cellFiltrationLT_le_LE (x : W) : cs.cellFiltrationLT c IC x ≤ cs.cellFiltrationLE c IC x :=
  fun _ hX => hX _ inferInstance fun _ ⟨w, hw, ⟨e⟩⟩ =>
    (cs.cellFiltrationLE c IC x).prop_of_iso e.symm
      fun _ _ hQ => hQ _ ⟨w, hw.1, ⟨Iso.refl _⟩⟩

/-- `IC_x` has an image in the cell subquotient `M_c`. -/
theorem exists_cellSubquotient_ic (x : W) : ∃ Y : cs.CellSubquotient c IC x,
    Nonempty (Y.obj ≅ (cs.cellFiltrationLT c IC x).isoModSerre.Q.obj (IC x)) :=
  ⟨⟨_, IC x, ic_mem_cellFiltrationLE cs c IC x, ⟨Iso.refl _⟩⟩, ⟨Iso.refl _⟩⟩

/-- In `M/M_{<c}` the zero endomorphism of `IC_w`, `w <LR x`, becomes invertible. -/
theorem isIso_Q_map_zero {w x : W} (h : cs.KLTwoSidedLT c w x) :
    IsIso ((cs.cellFiltrationLT c IC x).isoModSerre.Q.map (0 : IC w ⟶ IC w)) := by
  have hw := ic_mem_cellFiltrationLT cs c IC h
  refine MorphismProperty.Q_inverts _ _ ⟨?_, ?_⟩
  · exact (cs.cellFiltrationLT c IC x).prop_of_mono (kernel.ι _) hw
  · exact (cs.cellFiltrationLT c IC x).prop_of_epi (cokernel.π _) hw

/-- Zero objects of the cell subquotient `M_c` (abelian) lie in `M_{c,ss}`. -/
theorem cellSubquotientSemisimple_of_isZero (x : W) {Y : cs.CellSubquotient c IC x}
    (hY : IsZero Y) : cs.cellSubquotientSemisimple c IC x Y := by
  have := Subobject.subsingleton_of_isZero hY
  exact ⟨fun a => ⟨⊥, Subsingleton.elim ⊤ a ▸ isCompl_top_bot⟩⟩

variable [HasDerivedCategory.{w} C]

/-- `IC_x` in degree `0` lies in `DM_{≤c}`. -/
theorem ic_mem_derivedCellFiltrationLE (x : W) :
    cs.derivedCellFiltrationLE c IC x ((DerivedCategory.singleFunctor C 0).obj (IC x)) :=
  fun _ _ _ hQ => hQ _ ⟨IC x, ic_mem_cellFiltrationLE cs c IC x, ⟨Iso.refl _⟩⟩

/-- `DM_{<c} ⊆ DM_{≤c}`. -/
theorem derivedCellFiltrationLT_le_LE (x : W) :
    cs.derivedCellFiltrationLT c IC x ≤ cs.derivedCellFiltrationLE c IC x :=
  fun _ hX P hP hI hQ => hX P hP hI fun _ ⟨Y, hY, e⟩ =>
    hQ _ ⟨Y, cellFiltrationLT_le_LE cs c IC x Y hY, e⟩

/-- `IC_x` (in degree `0`) has an image in the Verdier quotient `DM_c`. -/
theorem exists_derivedCellSubquotient_ic (x : W) : ∃ Y : cs.DerivedCellSubquotient c IC x,
    Nonempty (Y.obj ≅ (cs.derivedCellFiltrationLT c IC x).trW.Q.obj
      ((DerivedCategory.singleFunctor C 0).obj (IC x))) :=
  ⟨⟨_, _, ic_mem_derivedCellFiltrationLE cs c IC x, ⟨Iso.refl _⟩⟩, ⟨Iso.refl _⟩⟩

end Filtration

section Convolution

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- For the convolution `X * Y = X`, `M • N = H^0(M) ≅ M` at `a = 0`. -/
theorem truncatedConvolution_const (M N : C) : Nonempty
    (((DerivedCategory.truncatedConvolution (Functor.const _) 0).obj M).obj N ≅ M) :=
  ⟨(DerivedCategory.singleFunctorCompHomologyFunctorIso C 0).app M⟩

/-- For `X * Y = X⟦-1⟧`, `M • N = H^1(M⟦-1⟧) ≅ H^0(M) ≅ M` at `a = 1` (the degree is `+a`). -/
theorem truncatedConvolution_shift (M N : C) : Nonempty
    (((DerivedCategory.truncatedConvolution
      (shiftFunctor (DerivedCategory C) (-1 : ℤ) ⋙ Functor.const _) 1).obj M).obj N ≅ M) := by
  refine ⟨?_⟩
  change (DerivedCategory.homologyFunctor C 1).obj ((shiftFunctor (DerivedCategory C) (-1 : ℤ)).obj
    ((DerivedCategory.singleFunctor C 0).obj M)) ≅ M
  have e := ((DerivedCategory.homologyFunctor C 0).shiftIso (-1) 1 0 (by norm_num)).app
    ((DerivedCategory.singleFunctor C 0).obj M)
  rw [DerivedCategory.shift_homologyFunctor, DerivedCategory.shift_homologyFunctor,
    Functor.comp_obj] at e
  exact e ≪≫ (DerivedCategory.singleFunctorCompHomologyFunctorIso C 0).app M

/-- For `X * Y = Y`, `M • N ≅ N` at `a = 0`: the second argument is the right factor. -/
theorem truncatedConvolution_flip (M N : C) : Nonempty
    (((DerivedCategory.truncatedConvolution (Functor.const _).flip 0).obj M).obj N ≅ N) :=
  ⟨(DerivedCategory.singleFunctorCompHomologyFunctorIso C 0).app N⟩

end Convolution

section Semisimple

/-- A module is a semisimple object of `ModuleCat R` iff it is a semisimple module. -/
theorem semisimple_moduleCat_iff (R : Type u) [Ring R] (N : ModuleCat.{u} R) :
    ObjectProperty.semisimple (ModuleCat.{u} R) N ↔ IsSemisimpleModule R N :=
  (ModuleCat.subobjectModule N).complementedLattice_iff.trans (isSemisimpleModule_iff R N).symm

/-- A zero object is semisimple. -/
theorem semisimple_of_isZero {C : Type u} [Category.{v} C] [Abelian C] {X : C} (hX : IsZero X) :
    ObjectProperty.semisimple C X := by
  have := Subobject.subsingleton_of_isZero hX
  exact ⟨fun a => ⟨⊥, Subsingleton.elim ⊤ a ▸ isCompl_top_bot⟩⟩

end Semisimple

section Bimodule

open UniversalEnvelopingAlgebra

variable {K : Type u} [Field K] {L : Type v} [LieRing L] [LieAlgebra K L]

set_option hygiene false in local notation "𝔘" => UniversalEnvelopingAlgebra K L

variable {W : Type x} (S : W → Type w) [∀ w, AddCommGroup (S w)] [∀ w, Module 𝔘 (S w)]

/-- The ideal of the empty cell is the whole algebra. -/
theorem cellIdeal_empty : cellIdeal K L S ∅ = ⊤ := by
  simp only [cellIdeal, Set.mem_empty_iff_false, not_false_eq_true, iInf_neg, iInf_top]

/-- `r ∈ I_c` iff `r` kills every `L_w`, `w ∈ c`. -/
theorem mem_cellIdeal_iff (c : Set W) (r : 𝔘) :
    r ∈ cellIdeal K L S c ↔ ∀ w ∈ c, ∀ m : S w, r • m = 0 := by
  simp only [cellIdeal, Submodule.mem_iInf, Module.mem_annihilator]

/-- If some `L_w`, `w ∈ c`, is the regular module, `I_c = 0`. -/
theorem cellIdeal_eq_bot_of_regular {c : Set W} {w : W} (hw : w ∈ c) (e : S w ≃ₗ[𝔘] 𝔘) :
    cellIdeal K L S c = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun r hr => ?_
  have h := congrArg e ((mem_cellIdeal_iff S c r).1 hr w hw (e.symm 1))
  simpa only [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one, map_zero] using h

variable (χ : Subalgebra.center K 𝔘 →ₐ[K] K) (N : Type w) [AddCommGroup N] [Module K N]
  [Module 𝔘 N] [Module 𝔘ᵐᵒᵖ N] [IsScalarTower K 𝔘 N] [IsScalarTower K 𝔘ᵐᵒᵖ N]
  [SMulCommClass 𝔘 𝔘ᵐᵒᵖ N]

/-- Reduced at `I = 𝔘` forces `N = 0`, through the left annihilator. -/
theorem subsingleton_of_isReducedBimodule_top_left (h : IsReducedBimodule K L χ ⊤ N) :
    Subsingleton N :=
  ⟨fun a b => by rw [← one_smul 𝔘 a, ← one_smul 𝔘 b, h.2.2.1 1 trivial, h.2.2.1 1 trivial]⟩

/-- Reduced at `I = 𝔘` forces `N = 0`, through the right annihilator. -/
theorem subsingleton_of_isReducedBimodule_top_right (h : IsReducedBimodule K L χ ⊤ N) :
    Subsingleton N :=
  ⟨fun a b => by
    rw [← one_smul 𝔘ᵐᵒᵖ a, ← one_smul 𝔘ᵐᵒᵖ b, ← MulOpposite.op_one, h.2.2.2 1 trivial,
      h.2.2.2 1 trivial]⟩

/-- The zero bimodule is reduced for every ideal. -/
theorem isReducedBimodule_punit (I : Ideal 𝔘) : IsReducedBimodule K L χ I PUnit.{w + 1} :=
  ⟨⟨inferInstance, fun _ => ⟨⊤, trivial, inferInstance, fun _ _ _ => trivial⟩⟩,
    Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _⟩

/-- In the bimodule `𝔘 ⧸ I`, the right action is right multiplication. -/
theorem op_smul_quotient_mk (I : Ideal 𝔘) [I.IsTwoSided] (r y : 𝔘) :
    MulOpposite.op r • Ideal.Quotient.mk I y = Ideal.Quotient.mk I (y * r) :=
  (map_mul (Ideal.Quotient.mk I) y r).symm

/-- Test of `I_c`, reduced form: `𝔘 ⧸ I` is a unit for convolution on bimodules reduced for
`I`, `(𝔘 ⧸ I) ∗ N ≅ N` (`[x] ⊗ n ↦ x n`). -/
theorem nonempty_convolution_quotient_linearEquiv (I : Ideal 𝔘) [I.IsTwoSided]
    (h : IsReducedBimodule K L χ I N) : Nonempty (Convolution K L (𝔘 ⧸ I) N ≃ₗ[𝔘] N) := by
  let g : 𝔘 ⧸ I →ₗ[𝔘] N →ₗ[K] N :=
    Submodule.liftQ I (LinearMap.toSpanSingleton 𝔘 (N →ₗ[K] N) LinearMap.id) fun r hr =>
      LinearMap.mem_ker.2 (LinearMap.ext fun n => h.2.2.1 r hr n)
  have hg : ∀ (y : 𝔘) (n : N), g (Ideal.Quotient.mk I y) n = y • n := fun _ _ => rfl
  let F : Convolution K L (𝔘 ⧸ I) N →ₗ[𝔘] N :=
    (balancingSubmodule K L (𝔘 ⧸ I) N).liftQ (AlgebraTensorModule.lift g) <| by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨a, r, b, rfl⟩
      induction a using Submodule.Quotient.induction_on with
      | H y =>
        change AlgebraTensorModule.lift g _ = 0
        rw [map_sub, AlgebraTensorModule.lift_tmul, AlgebraTensorModule.lift_tmul]
        change g (MulOpposite.op r • Ideal.Quotient.mk I y) b - g (Ideal.Quotient.mk I y) _ = 0
        rw [op_smul_quotient_mk, hg, hg, mul_smul, sub_self]
  have hF : ∀ (y : 𝔘) (n : N),
      F (Submodule.Quotient.mk (Ideal.Quotient.mk I y ⊗ₜ[K] n)) = y • n := fun _ _ => rfl
  have hl : ∀ z, Submodule.Quotient.mk ((1 : 𝔘 ⧸ I) ⊗ₜ[K] F z) = z := by
    intro z
    induction z using Submodule.Quotient.induction_on with
    | H t =>
      induction t using TensorProduct.induction_on with
      | zero => rw [Submodule.Quotient.mk_zero, map_zero, tmul_zero, Submodule.Quotient.mk_zero]
      | tmul a n =>
        induction a using Submodule.Quotient.induction_on with
        | H y =>
          change Submodule.Quotient.mk ((1 : 𝔘 ⧸ I) ⊗ₜ[K] F (Submodule.Quotient.mk
            (Ideal.Quotient.mk I y ⊗ₜ[K] n))) = _
          rw [hF]
          refine ((Submodule.Quotient.eq _).2 ?_).symm
          rw [balancingSubmodule]
          refine Submodule.subset_span ⟨Ideal.Quotient.mk I 1, y, n, ?_⟩
          rw [op_smul_quotient_mk, one_mul, map_one]
          rfl
      | add t₁ t₂ h₁ h₂ =>
        rw [Submodule.Quotient.mk_add, map_add, tmul_add, Submodule.Quotient.mk_add, h₁, h₂]
  have hr : ∀ n, F (Submodule.Quotient.mk ((1 : 𝔘 ⧸ I) ⊗ₜ[K] n)) = n := fun n =>
    (hF 1 n).trans (one_smul 𝔘 n)
  let G : N → Convolution K L (𝔘 ⧸ I) N := fun n => Submodule.Quotient.mk ((1 : 𝔘 ⧸ I) ⊗ₜ[K] n)
  exact ⟨LinearEquiv.ofBijective F ⟨Function.LeftInverse.injective (g := G) hl,
    Function.RightInverse.surjective (g := G) hr⟩⟩

variable {D : Type w} [AddCommGroup D] [Module (QuadSlotAlgebra K L) D]

/-- The slot ideal of the zero ideal is zero. -/
theorem slotIdeal_bot : slotIdeal K L (⊥ : Ideal 𝔘) = ⊥ := by
  refine Ideal.span_eq_bot.2 ?_
  rintro _ ⟨r, hr, h | h | h | h⟩ <;> rw [(Submodule.mem_bot K).1 hr] at h <;>
    rw [h] <;> simp only [zero_tmul, tmul_zero, MulOpposite.op_zero] <;> rfl

/-- Truncating by the zero ideal removes nothing. -/
theorem truncationSubmodule_bot : truncationSubmodule D (⊥ : Ideal 𝔘) = ⊥ := by
  rw [truncationSubmodule, slotIdeal_bot, Submodule.bot_smul]

/-- In `D_{≤c}`, every `t • e` with `t` in the slot ideal of `I` vanishes. -/
theorem cellTruncation_mk_eq_zero (I : Ideal 𝔘) {t : QuadSlotAlgebra K L}
    (ht : t ∈ slotIdeal K L I) (e : D) :
    (Submodule.Quotient.mk (t • e) : CellTruncation D I) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (Submodule.smul_mem_smul ht trivial)

/-- The inherited action: on `D_{≤c}`, `r ∈ I` acting in the fourth (right) slot is zero. -/
theorem slot_four_smul_cellTruncation_eq_zero (I : Ideal 𝔘) {r : 𝔘} (hr : r ∈ I)
    (q : CellTruncation D I) :
    (show QuadSlotAlgebra K L from
      ((1 : 𝔘) ⊗ₜ[K] (1 : 𝔘ᵐᵒᵖ)) ⊗ₜ[K] ((1 : 𝔘) ⊗ₜ[K] MulOpposite.op r)) • q = 0 := by
  induction q using Submodule.Quotient.induction_on with
  | H e =>
    rw [← Submodule.Quotient.mk_smul]
    exact cellTruncation_mk_eq_zero I
      (Ideal.subset_span ⟨r, hr, Or.inr (Or.inr (Or.inr rfl))⟩) e

/-- Truncating by `I = 𝔘` kills everything. -/
theorem subsingleton_cellTruncation_top : Subsingleton (CellTruncation D (⊤ : Ideal 𝔘)) := by
  have h1 : slotIdeal K L (⊤ : Ideal 𝔘) = ⊤ :=
    (Ideal.eq_top_iff_one _).2 (Ideal.subset_span ⟨1, trivial, Or.inl rfl⟩)
  refine Submodule.Quotient.subsingleton_iff.2 ?_
  rw [truncationSubmodule, h1, Submodule.top_smul]

/-- With no submodule in `HC_{<c×c}`, `R_c = D_{≤c}`. -/
theorem cellQuadromodule_mk_eq_zero_iff (I : Ideal 𝔘) (d : D) :
    (Submodule.Quotient.mk d : CellQuadromodule D I fun _ => False) = 0 ↔
      d ∈ truncationSubmodule D I := by
  simp only [Submodule.Quotient.mk_eq_zero, and_false, Set.ofPred_false, sSup_empty, bot_le,
    sup_of_le_left]

/-- If every submodule lies in `HC_{<c×c}`, `R_c = 0`. -/
theorem subsingleton_cellQuadromodule_true (I : Ideal 𝔘) :
    Subsingleton (CellQuadromodule D I fun _ => True) := by
  refine Submodule.Quotient.subsingleton_iff.2 (eq_top_iff.2 ?_)
  exact le_sup_of_le_right (le_sSup ⟨le_top, trivial⟩)

/-- In `R_c`, every `t • e` with `t` in the slot ideal of `I` vanishes. -/
theorem cellQuadromodule_mk_eq_zero (I : Ideal 𝔘) (P : Submodule (QuadSlotAlgebra K L) D → Prop)
    {t : QuadSlotAlgebra K L} (ht : t ∈ slotIdeal K L I) (e : D) :
    (Submodule.Quotient.mk (t • e) : CellQuadromodule D I P) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2
    (Submodule.mem_sup_left (Submodule.smul_mem_smul ht trivial))

/-- The inherited action: on `R_c`, `r ∈ I` acting in the first (left) slot is zero. -/
theorem slot_one_smul_cellQuadromodule_eq_zero (I : Ideal 𝔘)
    (P : Submodule (QuadSlotAlgebra K L) D → Prop) {r : 𝔘} (hr : r ∈ I)
    (q : CellQuadromodule D I P) :
    (show QuadSlotAlgebra K L from
      (r ⊗ₜ[K] (1 : 𝔘ᵐᵒᵖ)) ⊗ₜ[K] ((1 : 𝔘) ⊗ₜ[K] (1 : 𝔘ᵐᵒᵖ))) • q = 0 := by
  induction q using Submodule.Quotient.induction_on with
  | H e =>
    rw [← Submodule.Quotient.mk_smul]
    exact cellQuadromodule_mk_eq_zero I P (Ideal.subset_span ⟨r, hr, Or.inl rfl⟩) e

end Bimodule

section LusztigGroup

variable {k A : Type*} [Field k] [Group A] {ι : Type*}

/-- If only trivial representations occur, `G_c` is trivial. -/
theorem subsingleton_lusztigQuotient_trivial (V : Type*) [AddCommGroup V] [Module k V] :
    Subsingleton (Representation.lusztigQuotient fun _ : ι => Representation.trivial k A V) := by
  have : (MonoidHom.pi fun _ : ι => Representation.trivial k A V).ker = ⊤ := by
    ext g
    simp only [MonoidHom.mem_ker, Subgroup.mem_top, iff_true]
    funext i
    exact LinearMap.ext fun v => by
      simp only [MonoidHom.pi_apply, Representation.isTrivial_def, LinearMap.id_coe, id_eq,
        Pi.one_apply, Module.End.one_apply]
  refine ⟨fun a b => ?_⟩
  induction a using QuotientGroup.induction_on with | H a =>
  induction b using QuotientGroup.induction_on with | H b =>
  exact QuotientGroup.eq.2 (this ▸ Subgroup.mem_top _)

/-- If one representation occurring is faithful, `G_c = A`: the quotient map is injective. -/
theorem lusztigQuotient_mk_injective {V : ι → Type*} [∀ i, AddCommGroup (V i)]
    [∀ i, Module k (V i)] (ρ : ∀ i, Representation k A (V i)) (i : ι)
    (hi : Function.Injective (ρ i)) :
    Function.Injective (QuotientGroup.mk : A → Representation.lusztigQuotient ρ) := by
  intro a b hab
  have h : ρ i (a⁻¹ * b) = 1 := congrFun ((MonoidHom.mem_ker).1 (QuotientGroup.eq.1 hab)) i
  exact inv_mul_eq_one.1 (hi (h.trans (map_one (ρ i)).symm))

end LusztigGroup

section Assumption

/-- `B₂` is not of type A (`m = 4`). -/
theorem not_isTypeA_B_two : ¬(CoxeterMatrix.B 2).IsTypeA := fun h => by
  have := (h.1 0 1).2
  revert this
  decide

/-- The infinite dihedral Coxeter matrix (`m₀₁ = ∞`, encoded as `0`), affine `Ã₁`. -/
def infDihedral : CoxeterMatrix (Fin 2) :=
  ⟨!![1, 0; 0, 1], by ext i j; fin_cases i <;> fin_cases j <;> rfl,
    fun i => by fin_cases i <;> rfl, fun i j h => by
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | decide⟩

/-- The infinite dihedral group (`m₀₁ = ∞`) is not of type A. -/
theorem not_isTypeA_infDihedral : ¬infDihedral.IsTypeA := fun h => (h.1 0 1).1 rfl

/-- `A₁` is of type A. -/
theorem isTypeA_A_one : (CoxeterMatrix.A 1).IsTypeA := by
  refine ⟨fun i j => ?_, fun i => ?_, ?_⟩
  · rw [Subsingleton.elim i j, (CoxeterMatrix.A 1).diagonal]
    norm_num
  · have : {j | CoxeterMatrix.A 1 i j = 3} = ∅ := by
      ext j
      rw [Subsingleton.elim i j]
      simp only [Set.mem_ofPred_eq, CoxeterMatrix.diagonal, OfNat.one_ne_ofNat,
        Set.mem_empty_iff_false]
    simp only [this, Set.ncard_empty, zero_le]
  · have : (SimpleGraph.fromRel fun i j : Fin 1 => CoxeterMatrix.A 1 i j = 3) = ⊥ := by
      ext i j
      simp only [Subsingleton.elim i j, SimpleGraph.irrefl]
    rw [this]
    exact SimpleGraph.isAcyclic_bot

/-- In a trivial dual group the centralizer is connected, so (!) holds for every `G`. -/
theorem typeAOrConnectedCentralizer_punit {B : Type*} [Finite B] (M : CoxeterMatrix B) :
    M.TypeAOrConnectedCentralizer (1 : PUnit) :=
  Or.inr ⟨⟨1, Subgroup.one_mem _⟩, Set.subsingleton_of_subsingleton.isPreconnected⟩

/-- The discrete group `ℤ/2`. -/
abbrev ZTwo : Type := Multiplicative (ZMod 2)

instance : TopologicalSpace ZTwo := ⊥

instance : DiscreteTopology ZTwo := ⟨rfl⟩

/-- For `B₂` and `ζ = 1` in a disconnected `Ǧ = ℤ/2`, assumption (!) fails. -/
theorem not_typeAOrConnectedCentralizer_B_two :
    ¬(CoxeterMatrix.B 2).TypeAOrConnectedCentralizer (1 : ZTwo) := by
  rintro (h | h)
  · exact not_isTypeA_B_two h
  · have hs := h.isPreconnected.subsingleton
    have h1 : (1 : ZTwo) ∈ (Subgroup.centralizer {(1 : ZTwo)} : Set ZTwo) :=
      Subgroup.one_mem _
    have h2 : Multiplicative.ofAdd (1 : ZMod 2) ∈
        (Subgroup.centralizer {(1 : ZTwo)} : Set ZTwo) :=
      Subgroup.mem_centralizer_iff.2 fun g _ => mul_comm g _
    exact absurd (hs h1 h2) (by decide)

end Assumption

end CellSanity
