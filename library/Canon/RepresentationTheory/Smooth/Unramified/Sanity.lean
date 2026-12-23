import Canon.RepresentationTheory.Smooth.Unramified
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.RepresentationTheory.Coinduced
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

universe u

open CategoryTheory Polynomial AlgebraicGeometry.AffineGroupScheme
open scoped WithZero Matrix TensorProduct

noncomputable section

namespace AlgebraicGeometry.AffineGroupScheme.UnramifiedExample

variable {F : Type u} [Field F] (v : Valuation F ℤᵐ⁰)

/-- The identity character `t ↦ t` of `𝔾_m`. -/
def idChar : characterGroup (multiplicativeGroup.{u} F) :=
  ⟨fun R => MonoidHom.id (R : Type u)ˣ, fun _ _ _ _ => rfl⟩

/-- `ord_F(ϖ) = 1` for a uniformiser (`v ϖ = exp (-1)`). Catches the sign flip
`ord_F = +log v` (`|x| = q^{+ord x}`).
Catalogue: nt-con-the-map-ord-m. -/
theorem ordUnitsMul_uniformizer (ϖ : Fˣ) (hϖ : v ϖ = WithZero.exp (-1)) :
    Multiplicative.toAdd (v.ordUnitsMul ϖ) = 1 := by
  show -WithZero.log (v ϖ) = 1
  rw [hϖ, WithZero.log_exp, neg_neg]

/-- `ord_F(x) = 0` exactly for `x ∈ O_F^×` (`v x = 1`). Catches an `ord_F` vanishing on more than
`O_F^×` (e.g. built from `v x ≤ 1`).
Catalogue: nt-con-the-map-ord-m. -/
theorem ordUnitsMul_eq_one_iff (x : Fˣ) : v.ordUnitsMul x = 1 ↔ v x = 1 := by
  have hx : v x ≠ 0 := v.ne_zero_iff.2 x.ne_zero
  constructor
  · intro h
    have h' : Multiplicative.ofAdd (-WithZero.log (v x)) = 1 := h
    have h0 : WithZero.log (v x) = 0 := neg_eq_zero.1 (ofAdd_eq_one.1 h')
    rw [← WithZero.exp_log hx, h0, WithZero.exp_zero]
  · intro h
    show Multiplicative.ofAdd (-WithZero.log (v x)) = 1
    rw [h, WithZero.log_one, neg_zero, ofAdd_zero]

/-- `⟨ord_{𝔾_m}(ϖ), id⟩ = 1` for a uniformiser `ϖ` (`v ϖ = exp (-1)`). Catches the sign
flip in `ord_M` (`⟨ord_M m, χ⟩ = ord_F χ(m⁻¹)`) and a trivial `ord_M`.
Catalogue: nt-con-the-map-ord-m. -/
theorem ord_multiplicativeGroup_uniformizer (ϖ : Fˣ) (hϖ : v ϖ = WithZero.exp (-1)) :
    Multiplicative.toAdd (ord v (multiplicativeGroup F) ϖ idChar) = 1 := by
  show -WithZero.log (v ϖ) = 1
  rw [hϖ, WithZero.log_exp, neg_neg]

/-- `m ∈ M(F)^o` iff `χ(m) ∈ O_F^×` for every `χ ∈ X^*(M)` (the source's ⸢equivalently⸣). Catches
an `M(F)^o` that is not the kernel of `ord_M` (e.g. all of `M(F)`).
Catalogue: nt-def-the-subgroup-m-f-o-and-the-lattice-m. -/
theorem mem_ordKernel_iff (M : CommAlgCat.{u} F ⥤ GrpCat.{u}) (m : M.obj (.of F F)) :
    m ∈ ordKernel v M ↔ ∀ χ : characterGroup M, v (χ.1 (.of F F) m : F) = 1 := by
  rw [MonoidHom.mem_ker, MonoidHom.ext_iff]
  exact forall_congr' fun χ => ordUnitsMul_eq_one_iff v (χ.1 (.of F F) m)

/-- `Λ(M)` is the image of `ord_M`. Catches `Λ(M)` replaced by all of `X_*(M)`.
Catalogue: nt-def-the-subgroup-m-f-o-and-the-lattice-m. -/
theorem mem_ordLattice_iff (M : CommAlgCat.{u} F ⥤ GrpCat.{u})
    (l : characterGroup M →* Multiplicative ℤ) :
    l ∈ ordLattice v M ↔ ∃ m, ord v M m = l :=
  MonoidHom.mem_range

/-- The exact sequence `1 → M(F)^o → M(F) → Λ(M) → 1`: `M(F)/M(F)^o ≅ Λ(M)`. Catches an `M(F)^o`
or a `Λ(M)` that is not the kernel or image of `ord_M`.
Catalogue: nt-def-the-subgroup-m-f-o-and-the-lattice-m. -/
theorem nonempty_quotient_ordKernel_equiv_ordLattice (M : CommAlgCat.{u} F ⥤ GrpCat.{u}) :
    Nonempty (M.obj (.of F F) ⧸ ordKernel v M ≃* ordLattice v M) :=
  ⟨QuotientGroup.quotientKerEquivRange (ord v M)⟩

/-- `F[ℤ] = F[t, t⁻¹]`, the ring corepresenting `𝔾_m`, in `CommAlgCat F`. -/
abbrev laurentAlg (F : Type u) [Field F] : CommAlgCat.{u} F :=
  .of F (MonoidAlgebra F (Multiplicative ℤ))

/-- `F[t, t⁻¹] ⊗_F F[t, t⁻¹]`. -/
abbrev laurentAlg₂ (F : Type u) [Field F] : CommAlgCat.{u} F :=
  .of F (MonoidAlgebra F (Multiplicative ℤ) ⊗[F] MonoidAlgebra F (Multiplicative ℤ))

/-- The generator `t ∈ 𝔾_m(F[t, t⁻¹])`. -/
def laurentGen : (multiplicativeGroup.{u} F).obj (laurentAlg F) :=
  (MonoidAlgebra.of F (Multiplicative ℤ)).toHomUnits (.ofAdd 1)

/-- The comultiplication `t ↦ t ⊗ t`. -/
def laurentComul (F : Type u) [Field F] : laurentAlg F ⟶ laurentAlg₂ F :=
  CommAlgCat.ofHom (Bialgebra.comulAlgHom F _)

/-- `x ↦ x ⊗ 1`. -/
def laurentInl (F : Type u) [Field F] : laurentAlg F ⟶ laurentAlg₂ F :=
  CommAlgCat.ofHom Algebra.TensorProduct.includeLeft

/-- `x ↦ 1 ⊗ x`. -/
def laurentInr (F : Type u) [Field F] : laurentAlg F ⟶ laurentAlg₂ F :=
  CommAlgCat.ofHom Algebra.TensorProduct.includeRight

/-- `laurentInl` on elements. -/
theorem laurentInl_apply (x : MonoidAlgebra F (Multiplicative ℤ)) :
    (laurentInl F).hom x = x ⊗ₜ 1 := rfl

/-- `laurentInr` on elements. -/
theorem laurentInr_apply (x : MonoidAlgebra F (Multiplicative ℤ)) :
    (laurentInr F).hom x = 1 ⊗ₜ x := rfl

/-- The evaluation `F[t, t⁻¹] → R`, `t ↦ u`. -/
def laurentEval (R : CommAlgCat.{u} F) (u : (R : Type u)ˣ) : laurentAlg F ⟶ R :=
  CommAlgCat.ofHom (MonoidAlgebra.lift F R (Multiplicative ℤ)
    ((Units.coeHom R).comp (zpowersHom (R : Type u)ˣ u)))

/-- `laurentEval` on monomials. -/
theorem laurentEval_of (R : CommAlgCat.{u} F) (u : (R : Type u)ˣ) (g : Multiplicative ℤ) :
    (laurentEval R u).hom (MonoidAlgebra.of F (Multiplicative ℤ) g) =
      ((u ^ Multiplicative.toAdd g : (R : Type u)ˣ) : R) := by
  simp only [laurentEval, CommAlgCat.hom_ofHom, MonoidAlgebra.lift_of, MonoidHom.coe_comp,
    Function.comp_apply, zpowersHom_apply, Units.coeHom_apply]

/-- Naturality of a character of `𝔾_m`, on values. -/
theorem coe_char_map (χ : characterGroup (multiplicativeGroup.{u} F)) {R S : CommAlgCat.{u} F}
    (φ : R ⟶ S) (g : (multiplicativeGroup.{u} F).obj R) :
    ((χ.1 S (((multiplicativeGroup F).map φ).hom g) : (S : Type u)ˣ) : S) =
      φ.hom ((χ.1 R g : (R : Type u)ˣ) : R) :=
  congrArg Units.val (χ.2 R S φ g)

/-- Every character of `𝔾_m` is `x ↦ x^n` (`X^*(𝔾_m) = ℤ`): `χ(t) ∈ F[t, t⁻¹]` is group-like, so
a monomial `t^n`. -/
theorem exists_eq_zpow_idChar (χ : characterGroup (multiplicativeGroup.{u} F)) :
    ∃ n : ℤ, χ = idChar ^ n := by
  have ht : IsGroupLikeElem F (MonoidAlgebra.of F (Multiplicative ℤ) (.ofAdd 1)) :=
    MonoidAlgebra.isGroupLikeElem_of _
  have hg : IsGroupLikeElem F
      ((χ.1 (laurentAlg F) laurentGen : (laurentAlg F : Type u)ˣ) : laurentAlg F) := by
    constructor
    · have h := coe_char_map χ
        (CommAlgCat.ofHom (Bialgebra.counitAlgHom F (MonoidAlgebra F (Multiplicative ℤ))))
        laurentGen
      have h1 : ((multiplicativeGroup F).map
          (CommAlgCat.ofHom (Bialgebra.counitAlgHom F (MonoidAlgebra F (Multiplicative ℤ))))).hom
            laurentGen = 1 := Units.ext <| by
        show Bialgebra.counitAlgHom F _ (MonoidAlgebra.of F (Multiplicative ℤ) (.ofAdd 1)) = 1
        rw [Bialgebra.counitAlgHom_apply]
        exact ht.counit_eq_one
      rw [h1, map_one, Units.val_one, CommAlgCat.hom_ofHom, Bialgebra.counitAlgHom_apply] at h
      exact h.symm
    · have hΔ := coe_char_map χ (laurentComul F) laurentGen
      have hm : ((multiplicativeGroup F).map (laurentComul F)).hom laurentGen =
          ((multiplicativeGroup F).map (laurentInl F)).hom laurentGen *
            ((multiplicativeGroup F).map (laurentInr F)).hom laurentGen := Units.ext <| by
        show Bialgebra.comulAlgHom F _ (MonoidAlgebra.of F (Multiplicative ℤ) (.ofAdd 1)) =
          laurentInl F (MonoidAlgebra.of F (Multiplicative ℤ) (.ofAdd 1)) *
            laurentInr F (MonoidAlgebra.of F (Multiplicative ℤ) (.ofAdd 1))
        rw [Bialgebra.comulAlgHom_apply, ht.comul_eq_tmul_self, laurentInl_apply,
          laurentInr_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [hm, map_mul, Units.val_mul, coe_char_map, coe_char_map, laurentInl_apply,
        laurentInr_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] at hΔ
      exact hΔ.symm
  obtain ⟨g, hg⟩ := MonoidAlgebra.isGroupLikeElem_iff_mem_range_of.1 hg
  refine ⟨Multiplicative.toAdd g,
    Subtype.ext (funext fun R => MonoidHom.ext fun (u : (R : Type u)ˣ) => ?_)⟩
  have h := coe_char_map χ (laurentEval R u) laurentGen
  have h2 : ((multiplicativeGroup F).map (laurentEval R u)).hom laurentGen = u := Units.ext <| by
    show (laurentEval R u).hom (MonoidAlgebra.of F (Multiplicative ℤ) (.ofAdd 1)) = _
    rw [laurentEval_of, toAdd_ofAdd, zpow_one]
  rw [h2, ← hg, laurentEval_of] at h
  exact Units.ext h

/-- Test (characterisation item 4): if `v` has a uniformiser `ϖ` (`v ϖ = exp (-1)`), then
`Λ(𝔾_m) = X_*(𝔾_m)`: `ord_{𝔾_m}` is onto `Hom(X^*(𝔾_m), ℤ)`, `ϖ^k ↦ (x ↦ x^n) ↦ nk`. Catches
`Λ(M)` replaced by a proper subgroup (e.g. `0`, or `ord_M` scaled by `2`).
Catalogue: nt-def-the-subgroup-m-f-o-and-the-lattice-m. -/
theorem ordLattice_multiplicativeGroup_eq_top (ϖ : Fˣ) (hϖ : v ϖ = WithZero.exp (-1)) :
    ordLattice v (multiplicativeGroup.{u} F) = ⊤ := by
  refine eq_top_iff.2 fun l _ => ⟨(ϖ ^ Multiplicative.toAdd (l idChar) : Fˣ),
    MonoidHom.ext fun χ => ?_⟩
  obtain ⟨n, rfl⟩ := exists_eq_zpow_idChar χ
  rw [map_zpow, map_zpow]
  congr 1
  show v.ordUnitsMul (ϖ ^ Multiplicative.toAdd (l idChar)) = l idChar
  have hϖ' : v.ordUnitsMul ϖ = .ofAdd 1 := by
    show Multiplicative.ofAdd (-WithZero.log (v ϖ)) = _
    rw [hϖ, WithZero.log_exp, neg_neg]
  rw [map_zpow, hϖ', ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]

/-- Degenerate: for the trivial valuation (`v x = 1` for `x ≠ 0`), `Λ(M) = 0` for every `M`.
Catches `Λ(M)` replaced by all of `X_*(M)`, or a `Λ(M)` not built from `v`.
Catalogue: nt-def-the-subgroup-m-f-o-and-the-lattice-m. -/
theorem ordLattice_one_valuation [DecidableEq F] (M : CommAlgCat.{u} F ⥤ GrpCat.{u}) :
    ordLattice (1 : Valuation F ℤᵐ⁰) M = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨m, rfl⟩
  refine Subgroup.mem_bot.2 (MonoidHom.ext fun χ => ?_)
  show Multiplicative.ofAdd (-WithZero.log ((1 : Valuation F ℤᵐ⁰) _)) = 1
  rw [Valuation.one_apply_of_ne_zero (Units.ne_zero _), WithZero.log_one, neg_zero, ofAdd_zero]

/-- Non-instance: a uniformiser of `𝔾_m(F) = F^×` is not in `𝔾_m(F)^o`. Catches `M(F)^o = M(F)`.
Catalogue: nt-def-the-subgroup-m-f-o-and-the-lattice-m. -/
theorem uniformizer_not_mem_ordKernel (ϖ : Fˣ) (hϖ : v ϖ = WithZero.exp (-1)) :
    (ϖ : (multiplicativeGroup F).obj (.of F F)) ∉ ordKernel v (multiplicativeGroup F) := fun h =>
  zero_ne_one (α := ℤ) ((congrArg (fun f => Multiplicative.toAdd (f idChar))
    (MonoidHom.mem_ker.1 h)).symm.trans (ord_multiplicativeGroup_uniformizer v ϖ hϖ))

/-- Torsion elements of `M(F)` lie in `M(F)^o` (`Λ(M)` is torsion free). Catches an `M(F)^o`
smaller than `ker ord_M` (e.g. trivial).
Catalogue: nt-def-the-subgroup-m-f-o-and-the-lattice-m. -/
theorem mem_ordKernel_of_pow_eq_one (M : CommAlgCat.{u} F ⥤ GrpCat.{u}) {m : M.obj (.of F F)}
    {n : ℕ} (hn : n ≠ 0) (hm : m ^ n = 1) : m ∈ ordKernel v M :=
  MonoidHom.mem_ker.2 <| MonoidHom.ext fun χ => by
    have h : v.ordUnitsMul (χ.1 (.of F F) m) ^ n = 1 := by
      rw [← map_pow, ← map_pow, hm, map_one, map_one]
    have h2 := congrArg Multiplicative.toAdd h
    rw [toAdd_pow, toAdd_one, nsmul_eq_mul, mul_eq_zero] at h2
    exact toAdd_eq_zero.1 (h2.resolve_left (Nat.cast_ne_zero.2 hn))

/-- `χ` is unramified iff `M(F)^o ≤ ker χ`. Catches ⸢unramified⸣ read as no condition, or as
trivial on all of `M(F)`.
Catalogue: nt-def-unramified-character-2. -/
theorem mem_unramifiedCharacters_iff (M : CommAlgCat.{u} F ⥤ GrpCat.{u})
    (χ : M.obj (.of F F) →* ℂˣ) : χ ∈ unramifiedCharacters v M ↔ ordKernel v M ≤ χ.ker :=
  ⟨fun h _ hm => h _ hm, fun h _ hm => h hm⟩

/-- Every character of `M(F)` factoring through `ord_M` (i.e. through `Λ(M)`) is unramified.
Catches ⸢unramified⸣ read as trivial on all of `M(F)`.
Catalogue: nt-def-unramified-character-2. -/
theorem comp_ord_mem_unramifiedCharacters (M : CommAlgCat.{u} F ⥤ GrpCat.{u})
    (ψ : (characterGroup M →* Multiplicative ℤ) →* ℂˣ) :
    ψ.comp (ord v M) ∈ unramifiedCharacters v M := fun m hm => by
  rw [MonoidHom.comp_apply, MonoidHom.mem_ker.1 hm, map_one]

/-- The inclusion `ℚ^× ⊆ ℂ^×` as a quasi-character of `𝔾_m(ℚ)`. -/
def inclChar : (multiplicativeGroup ℚ).obj (.of ℚ ℚ) →* ℂˣ :=
  Units.map (Rat.castHom ℂ).toMonoidHom

/-- Non-instance: the inclusion `ℚ^× ⊆ ℂ^×` is ramified for every valuation `v` of `ℚ`
(`-1 ∈ 𝔾_m(ℚ)^o` but `-1 ↦ -1`). Catches ⸢unramified⸣ read as no condition.
Catalogue: nt-def-unramified-character-2. -/
theorem inclChar_not_mem_unramifiedCharacters (v : Valuation ℚ ℤᵐ⁰) :
    inclChar ∉ unramifiedCharacters v (multiplicativeGroup ℚ) := fun h => by
  have h1 := h (-1 : ℚˣ) (mem_ordKernel_of_pow_eq_one v _ two_ne_zero
    (neg_one_sq : (-1 : ℚˣ) ^ 2 = 1))
  have h2 : ((inclChar (-1 : ℚˣ) : ℂˣ) : ℂ) = -1 := by
    show (((-1 : ℚˣ) : ℚ) : ℂ) = -1
    simp
  rw [h1, Units.val_one] at h2
  norm_num at h2

end AlgebraicGeometry.AffineGroupScheme.UnramifiedExample

namespace MonoidHom.RegularExample

open DihedralGroup

/-- The rotations `ℤ → D_∞`, `k ↦ r k`. -/
def rot : Multiplicative ℤ →* DihedralGroup 0 where
  toFun k := r (Multiplicative.toAdd k : ZMod 0)
  map_one' := rfl
  map_mul' _ _ := (r_mul_r _ _).symm

/-- The image of `rot` is the rotations. -/
theorem mem_range_rot (x : DihedralGroup 0) : x ∈ rot.range ↔ ∃ k : ZMod 0, x = r k :=
  ⟨fun ⟨_, hk⟩ => ⟨_, hk.symm⟩, fun ⟨k, hk⟩ => ⟨.ofAdd k, hk.symm⟩⟩

/-- `2 ∈ ℂ^×`. -/
def twoUnit : ℂˣ := Units.mk0 2 two_ne_zero

/-- The trivial character is regular exactly when `W` is trivial. Catches a regularity condition
that ignores the normaliser.
Catalogue: nt-def-regular-character. -/
theorem isRegularCharacter_one_iff {M G : Type*} [Group M] [Group G] (ι : M →* G) :
    ι.IsRegularCharacter 1 ↔ Subgroup.normalizer (ι.range : Set G) ≤ ι.range :=
  ⟨fun h n hn => h n hn fun _ _ _ => rfl, fun h _ hn _ => h hn⟩

/-- `k ↦ 2^k` on the rotations of `D_∞` is regular although `W = ℤ/2` is not trivial
(`w` sends it to `k ↦ 2^{-k}`). Catches the stabiliser condition dropped (regular iff `W = 1`).
Catalogue: nt-def-regular-character. -/
theorem rot_isRegularCharacter_two : rot.IsRegularCharacter (zpowersHom ℂˣ twoUnit) := by
  intro n _ hfix
  cases n with
  | r j => exact (mem_range_rot _).2 ⟨j, rfl⟩
  | sr j =>
    exfalso
    have h := hfix (.ofAdd 1) (.ofAdd (-1)) (by
      show r (-1) = sr j * r 1 * (sr j)⁻¹
      rw [inv_sr, sr_mul_r, sr_mul_sr]
      congr 1; ring)
    simp only [zpowersHom_apply, toAdd_ofAdd, zpow_neg, zpow_one] at h
    have h' := congrArg Units.val h
    rw [Units.val_inv_eq_inv_val] at h'
    norm_num [twoUnit] at h'

/-- Non-instance: the trivial character of the rotations of `D_∞` is not regular (`W ≠ 1`).
Catches a regularity condition that holds vacuously (e.g. `n ∈ G` replaced by `n ∈ M`).
Catalogue: nt-def-regular-character. -/
theorem rot_not_isRegularCharacter_one : ¬ rot.IsRegularCharacter 1 := fun h => by
  have hs : sr (0 : ZMod 0) ∈ Subgroup.normalizer (rot.range : Set (DihedralGroup 0)) := by
    rw [Subgroup.mem_set_normalizer_iff]
    intro x
    simp only [SetLike.mem_coe, mem_range_rot]
    cases x with
    | r k =>
      rw [inv_sr, sr_mul_r, sr_mul_sr]
      exact ⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩⟩
    | sr k =>
      rw [inv_sr, sr_mul_sr, r_mul_sr]
      simp
  obtain ⟨_, hk⟩ := (mem_range_rot _).1 (h _ hs fun _ _ _ => rfl)
  simp at hk

end MonoidHom.RegularExample

namespace Subgroup.PrincipalSeriesExample

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (P : Subgroup G)
  [LocallyCompactSpace P] {F : Type u} [Field F] (v : Valuation F ℤᵐ⁰)
  {M : CommAlgCat.{u} F ⥤ GrpCat.{u}} (π : P →* M.obj (.of F F)) (χ : unramifiedCharacters v M)

/-- `I(χ)` is smooth: every vector of `I(χ)` is fixed by some open subgroup of `G`. This guards
against the smoothness condition being dropped or weakened (e.g. to invariance under a closed
subgroup).
Catalogue: nt-def-unramified-principal-series-representation. -/
theorem unramifiedPrincipalSeries_smooth (f : P.smoothInducedSpace fun p =>
      ((NNReal.sqrt (MeasureTheory.Measure.modularCharacter p) : ℝ) : ℂ) * (χ.1 (π p) : ℂ)) :
    ∃ U : Subgroup G, IsOpen (U : Set G) ∧ ∀ k ∈ U, P.unramifiedPrincipalSeries v π χ k f = f := by
  obtain ⟨_, U, hU, hfU⟩ := f.2
  exact ⟨U, hU, fun k hk => Subtype.ext (funext fun g => hfU g k hk)⟩

/-- Vectors of `I(χ)` transform on the left by `δ_P^{1/2} χ`, with `δ_P` Mathlib's modular
character of `P(F)`: `f(pg) = δ_P(p)^{1/2} χ(π p) f(g)`. Catches a transformation law
`f(pg) = σ(p⁻¹) f(g)` in the induced space.
Catalogue: nt-def-unramified-principal-series-representation. -/
theorem unramifiedPrincipalSeries_mul_left (f : P.smoothInducedSpace fun p =>
      ((NNReal.sqrt (MeasureTheory.Measure.modularCharacter p) : ℝ) : ℂ) * (χ.1 (π p) : ℂ))
    (p : P) (g : G) : f.1 (p * g) =
      ((NNReal.sqrt (MeasureTheory.Measure.modularCharacter p) : ℝ) : ℂ) * χ.1 (π p) * f.1 g :=
  f.2.1 p g

/-- `G` acts on `I(χ)` (the `δ_P^{1/2}`-normalised space) by right translation:
`(h · f)(g) = f(gh)`. Catches the unnormalised or `δ_P^{-1/2}` induction, and a trivial action.
Catalogue: nt-def-unramified-principal-series-representation. -/
theorem unramifiedPrincipalSeries_apply (h g : G) (f : P.smoothInducedSpace fun p =>
      ((NNReal.sqrt (MeasureTheory.Measure.modularCharacter p) : ℝ) : ℂ) * (χ.1 (π p) : ℂ)) :
    (P.unramifiedPrincipalSeries v π χ h f).1 g = f.1 (g * h) := rfl

end Subgroup.PrincipalSeriesExample

namespace Subgroup.PrincipalSeriesExample

/-- The one-dimensional representation `p ↦ σ(p)` of `P` on `ℂ`. -/
def charRep {P : Type*} [Group P] (σ : P →* ℂ) : Representation ℂ P ℂ :=
  (Algebra.lsmul ℂ ℂ ℂ).toMonoidHom.comp σ

/-- (agreement with Mathlib): for multiplicative `σ`, the carrier of `Ind_P^G σ` is Mathlib's
`Representation.coindV P.subtype σ` intersected with the smooth functions. Catches a transformation
law or a smoothness condition differing from Mathlib's coinduction.
Catalogue: nt-def-unramified-principal-series-representation. -/
theorem mem_smoothInducedSpace_iff_mem_coindV {G : Type*} [Group G] [TopologicalSpace G]
    (P : Subgroup G) (σ : P →* ℂ) (f : G → ℂ) :
    f ∈ P.smoothInducedSpace σ ↔ f ∈ Representation.coindV P.subtype (charRep σ) ∧
      ∃ U : Subgroup G, IsOpen (U : Set G) ∧ ∀ g, ∀ u ∈ U, f (g * u) = f g :=
  Iff.rfl

/-- (agreement with Mathlib): `inducedRep` is Mathlib's `Representation.coind P.subtype σ`
(right translation) on the smooth vectors. Catches an action other than right translation.
Catalogue: nt-def-unramified-principal-series-representation. -/
theorem coe_inducedRep_eq_coind {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (P : Subgroup G) (σ : P →* ℂ) (h : G) (f : P.smoothInducedSpace σ) :
    ((P.inducedRep σ h f : P.smoothInducedSpace σ) : G → ℂ) =
      (Representation.coind P.subtype (charRep σ) h
        ⟨f, ((mem_smoothInducedSpace_iff_mem_coindV P σ f).1 f.2).1⟩ : G → ℂ) :=
  rfl

/-- `P = G` commutative: `δ_P = 1` (Mathlib's modular character of a commutative group),
so `G` acts on `I(χ)` by the scalar `χ(π g)`. Catches a `δ_P` that is not trivial on unimodular
`P`, and a transformation law on the wrong side.
Catalogue: nt-def-unramified-principal-series-representation. -/
theorem unramifiedPrincipalSeries_top_of_comm {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace (⊤ : Subgroup G)] {F : Type u} [Field F]
    (v : Valuation F ℤᵐ⁰) {M : CommAlgCat.{u} F ⥤ GrpCat.{u}}
    (π : (⊤ : Subgroup G) →* M.obj (.of F F)) (χ : unramifiedCharacters v M) (g : G)
    (f : (⊤ : Subgroup G).smoothInducedSpace fun p =>
      ((NNReal.sqrt (MeasureTheory.Measure.modularCharacter p) : ℝ) : ℂ) * (χ.1 (π p) : ℂ)) :
    (⊤ : Subgroup G).unramifiedPrincipalSeries v π χ g f =
      ((χ.1 (π ⟨g, Subgroup.mem_top g⟩) : ℂˣ) : ℂ) • f := by
  have hδ : ∀ p : (⊤ : Subgroup G), MeasureTheory.Measure.modularCharacter p = 1 := by
    intro p
    change MeasureTheory.Measure.modularCharacterFun p = 1
    borelize ↥(⊤ : Subgroup G)
    rw [MeasureTheory.Measure.modularCharacterFun_eq_haarScalarFactor
      MeasureTheory.Measure.haar p]
    have hc : (fun x : (⊤ : Subgroup G) => x * p) = (fun x => p * x) :=
      funext fun x => mul_comm x p
    have hmap : MeasureTheory.Measure.map (fun x : (⊤ : Subgroup G) => x * p)
        MeasureTheory.Measure.haar = MeasureTheory.Measure.haar := by
      rw [hc]; exact MeasureTheory.map_mul_left_eq_self _ _
    simp only [hmap, MeasureTheory.Measure.haarScalarFactor_self]
  refine Subtype.ext (funext fun x => ?_)
  show f.1 (x * g) = ((χ.1 (π ⟨g, Subgroup.mem_top g⟩) : ℂˣ) : ℂ) * f.1 x
  rw [mul_comm x g]
  have h := f.2.1 ⟨g, Subgroup.mem_top g⟩ x
  rw [h]
  dsimp only
  rw [hδ, NNReal.sqrt_one, NNReal.coe_one, Complex.ofReal_one, one_mul]

/-- Degenerate: `G` discrete and `P = 1`: the `δ_P^{1/2} χ`-space is all of `G → ℂ`. Catches a
smoothness condition that is not satisfied by every function on a discrete group, and a `σ` with
`σ(1) ≠ 1`.
Catalogue: nt-def-unramified-principal-series-representation. -/
theorem smoothInducedSpace_bot_eq_top {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [DiscreteTopology G] {F : Type u} [Field F] (v : Valuation F ℤᵐ⁰)
    {M : CommAlgCat.{u} F ⥤ GrpCat.{u}} (π : (⊥ : Subgroup G) →* M.obj (.of F F))
    (χ : unramifiedCharacters v M) :
    (⊥ : Subgroup G).smoothInducedSpace (fun p =>
      ((NNReal.sqrt (MeasureTheory.Measure.modularCharacter p) : ℝ) : ℂ) * (χ.1 (π p) : ℂ)) =
      ⊤ := by
  refine eq_top_iff.2 fun f _ => ⟨fun p g => ?_, ⊥, isOpen_discrete _, fun g u hu => ?_⟩
  · obtain rfl : p = 1 := Subtype.ext (Subgroup.mem_bot.1 p.2)
    dsimp only
    simp only [map_one, NNReal.sqrt_one, NNReal.coe_one, Complex.ofReal_one, Units.val_one,
      OneMemClass.coe_one, one_mul]
  · rw [Subgroup.mem_bot.1 hu, mul_one]

end Subgroup.PrincipalSeriesExample

namespace ConjClasses.SatakeExample

/-- Test (`GL_n`): the Satake parameters of the class of `diag(d_1, …, d_n)` are
`{d_1, …, d_n}`, with multiplicity. Catches eigenvalues without multiplicity, or inverted.
Catalogue: nt-def-satake-parameters. -/
theorem satakeParameters_diagonal {n : ℕ} (t : GL (Fin n) ℂ) (d : Fin n → ℂ)
    (ht : (t : Matrix (Fin n) (Fin n) ℂ) = Matrix.diagonal d) :
    satakeParameters (MonoidHom.id _) (ConjClasses.mk t) = Finset.univ.val.map d := by
  have h : (∏ i, (X - C (d i)) : ℂ[X]) = ((Finset.univ.val.map d).map fun a => X - C a).prod := by
    rw [Multiset.map_map]; rfl
  show (t : Matrix (Fin n) (Fin n) ℂ).charpoly.roots = _
  rw [ht, Matrix.charpoly_diagonal, h, roots_multiset_prod_X_sub_C]

/-- Degenerate: the class of the identity of `GL_n(ℂ)` has Satake parameters `1, …, 1` (`n` times).
Catches eigenvalues counted without multiplicity.
Catalogue: nt-def-satake-parameters. -/
theorem satakeParameters_one (n : ℕ) :
    satakeParameters (MonoidHom.id (GL (Fin n) ℂ)) (ConjClasses.mk 1) =
      Multiset.replicate n 1 := by
  show ((1 : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ).charpoly.roots = _
  rw [Units.val_one, Matrix.charpoly_one, ← C_1, roots_pow, roots_X_sub_C, Fintype.card_fin,
    Multiset.nsmul_singleton]

end ConjClasses.SatakeExample
