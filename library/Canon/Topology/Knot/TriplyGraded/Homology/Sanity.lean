import Canon.Topology.Knot.TriplyGraded.Homology
import Mathlib.LinearAlgebra.ExteriorPower.Basis

namespace TriplyGraded.Sanity

open CategoryTheory CategoryTheory.Limits TriplyGraded

open scoped GradedBimodule

/-- For `p > n`, the exterior power `⋀^p ℚ^n` is zero: its basis is indexed by the `p`-element
subsets of `Fin n`, and there are none.

See more: Elias–Hogancamp, On the computation of torus link homology, §4.1, pdf p. 26.
Catalogue: qt-def-hochschild-complex-hh-of-a-complex-of-soergel-bimodules. -/
theorem exteriorPower_subsingleton {n p : ℕ} (h : n < p) :
    Subsingleton (⋀[ℚ]^p (Fin n → ℚ)) := by
  have : IsEmpty (Set.powersetCard (Fin n) p) := ⟨fun s => by
    have h1 := Set.powersetCard.card_eq s
    have h2 := Finset.card_le_univ (s : Finset (Fin n))
    rw [Fintype.card_fin] at h2
    omega⟩
  exact ((Pi.basisFun ℚ (Fin n)).exteriorPower p).repr.toEquiv.subsingleton

/-- For `p > n`, the internal-degree-`e` Koszul term `p` of any graded bimodule is zero.

See more: Elias–Hogancamp, On the computation of torus link homology, §4.1, pdf p. 26.
Catalogue: qt-def-hochschild-complex-hh-of-a-complex-of-soergel-bimodules. -/
theorem isZero_koszulGraded_X {n p : ℕ} (h : n < p) (M : Bim n) (e : ℤ) :
    IsZero ((koszulGraded M e).X p) := by
  have := exteriorPower_subsingleton h
  have h0 : ∀ x : TensorProduct ℚ (⋀[ℚ]^p (Fin n → ℚ)) M.bimod, x = 0 := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => rfl
    | tmul ω m => rw [Subsingleton.elim ω 0, TensorProduct.zero_tmul]
    | add x z hx hz => rw [hx, hz, add_zero]
  have hs : Subsingleton (TensorProduct ℚ (⋀[ℚ]^p (Fin n → ℚ)) M.bimod) :=
    ⟨fun x y => (h0 x).trans (h0 y).symm⟩
  have hp : Subsingleton (koszulPiece M p e) :=
    ⟨fun x y => Subtype.ext (hs.elim x.1 y.1)⟩
  exact ModuleCat.isZero_of_subsingleton (ModuleCat.of ℚ (koszulPiece M p e))

/-- In Hochschild degree `k > n` the Hochschild complex `HH(C)` is zero in every homological
degree, for every bounded complex `C` of graded `R_n`-bimodules.
See more: Elias–Hogancamp, On the computation of torus link homology, §4.1, pdf pp. 25–26.
Catalogue: qt-def-hochschild-complex-hh-of-a-complex-of-soergel-bimodules. -/
theorem isZero_HH_X {n k : ℕ} (hk : n < k) (C : CochainComplex (Bim n) ℤ) (a b : ℤ)
    [C.IsStrictlyGE a] [C.IsStrictlyLE b] (e j : ℤ) :
    IsZero ((HH n C a b k e).X j) :=
  ShortComplex.isZero_homology_of_isZero_X₂ _ (isZero_koszulGraded_X hk (C.X j) e)

/-- The Koszul generator `x_i ⊗ 1 − 1 ⊗ x_i` raises the internal degree by two (`deg x_i = 2`,
pdf p. 17), at one strand, for a bimodule element of degree `5`.
See more: Elias–Hogancamp, On the computation of torus link homology, §2.4, pdf p. 17.
Catalogue: qt-def-hochschild-complex-hh-of-a-complex-of-soergel-bimodules. -/
example (M : Bim 1) (m : M.bimod) (hm : m ∈ M.grading 5) : koszulEnd M 0 m ∈ M.grading 7 :=
  koszulEnd_mem M 0 hm

open TensorProduct

/-- The ring `R_1 = ℚ[x]`, `deg x = 2`, rendered as the symmetric algebra of `ℚ^1`.

See more: Elias–Hogancamp, On the computation of torus link homology, §2.4, pdf p. 17.
Catalogue: qt-def-triply-graded-homology-hhh-of-a-braid-word. -/
abbrev R1 := SymmetricAlgebra ℚ (Fin 1 → ℚ)

/-- The action `a ⊗ b ↦ a b` of `R_1 ⊗ R_1^{op}` on `R_1`: `R_1` as a bimodule over itself.

See more: Elias–Hogancamp, On the computation of torus link homology, §2.4, pdf p. 17.
Catalogue: qt-def-triply-graded-homology-hhh-of-a-braid-word. -/
noncomputable def act : R1 ⊗[ℚ] R1ᵐᵒᵖ →ₐ[ℚ] R1 :=
  (Algebra.TensorProduct.lmul' ℚ).comp
    (Algebra.TensorProduct.map (AlgHom.id ℚ R1) (AlgEquiv.toOpposite ℚ R1).symm.toAlgHom)

/-- The action of `a ⊗ b` on `R_1` is multiplication by `a b`.

See more: Elias–Hogancamp, On the computation of torus link homology, §2.4, pdf p. 17.
Catalogue: qt-def-triply-graded-homology-hhh-of-a-braid-word. -/
theorem act_tmul (a : R1) (b : R1ᵐᵒᵖ) : act (a ⊗ₜ b) = a * b.unop := by
  simp [act]

/-- `R_1` as a module over `R_1 ⊗ R_1^{op}`, through `act`. A local instance.

See more: Elias–Hogancamp, On the computation of torus link homology, §2.4, pdf p. 17.
Catalogue: qt-def-triply-graded-homology-hhh-of-a-braid-word. -/
noncomputable abbrev actModule : Module (R1 ⊗[ℚ] R1ᵐᵒᵖ) R1 := Module.compHom R1 act.toRingHom

attribute [local instance] actModule

/-- `R_1 = ℚ[x]` as a graded bimodule over itself, with its grading `deg x = 2`: the monoidal
identity `R` of pdf p. 17, at one strand.

See more: Elias–Hogancamp, On the computation of torus link homology, §2.4, pdf p. 17.
Catalogue: qt-def-triply-graded-homology-hhh-of-a-braid-word. -/
noncomputable def reg : Bim 1 where
  bimod := ModuleCat.of (R1 ⊗[ℚ] R1ᵐᵒᵖ) R1
  grading i := (SymmetricAlgebra.doubledIntGrading ℚ (Fin 1 → ℚ) i).toAddSubgroup
  isGrading :=
    { isInternal :=
        DirectSum.Decomposition.isInternal (SymmetricAlgebra.doubledIntGrading ℚ (Fin 1 → ℚ))
      left_mem := fun {i j r m} hr hm => by
        have hm' : m ∈ SymmetricAlgebra.doubledIntGrading ℚ (Fin 1 → ℚ) j := hm
        change act (r ⊗ₜ 1) * m ∈ SymmetricAlgebra.doubledIntGrading ℚ (Fin 1 → ℚ) (i + j)
        rw [act_tmul]
        simpa using SetLike.mul_mem_graded hr hm'
      right_mem := fun {i j r m} hr hm => by
        have hm' : m ∈ SymmetricAlgebra.doubledIntGrading ℚ (Fin 1 → ℚ) j := hm
        change act (1 ⊗ₜ MulOpposite.op r) * m ∈
          SymmetricAlgebra.doubledIntGrading ℚ (Fin 1 → ℚ) (j + i)
        rw [act_tmul]
        simpa [mul_comm] using SetLike.mul_mem_graded hm' hr }

/-- `R_1` has nothing in degree `−2`.

See more: Elias–Hogancamp, On the computation of torus link homology, §2.4, pdf p. 17.
Catalogue: qt-def-triply-graded-homology-hhh-of-a-braid-word. -/
theorem grading_neg : SymmetricAlgebra.doubledIntGrading ℚ (Fin 1 → ℚ) (-2) = ⊥ :=
  le_bot_iff.1 (iSup₂_le fun n hn => by omega)

/-- The augmentation `ℚ[x] → ℚ`, `x ↦ 0`, as a `ℚ`-linear map on the bimodule `R_1`.

See more: Elias–Hogancamp, On the computation of torus link homology, §4.1, pdf p. 26.
Catalogue: qt-def-triply-graded-homology-hhh-of-a-braid-word. -/
noncomputable def eps : reg.bimod →ₗ[ℚ] ℚ where
  toFun r := SymmetricAlgebra.algebraMapInv (R := ℚ) (M := Fin 1 → ℚ) (show R1 from r)
  map_add' x y := map_add _ (show R1 from x) (show R1 from y)
  map_smul' c x := by
    change SymmetricAlgebra.algebraMapInv
      (act (algebraMap ℚ (R1 ⊗[ℚ] R1ᵐᵒᵖ) c) * (show R1 from x)) = _
    have key : ∀ y : R1, SymmetricAlgebra.algebraMapInv (algebraMap ℚ R1 c * y) =
        c * SymmetricAlgebra.algebraMapInv (R := ℚ) (M := Fin 1 → ℚ) y := fun y => by
      rw [map_mul, AlgHom.commutes]
      rfl
    simp only [Algebra.TensorProduct.algebraMap_apply, act_tmul, MulOpposite.unop_one, mul_one]
    exact key (show R1 from x)

/-- The basis of `⋀^1 ℚ^1` coming from the standard basis of `ℚ^1`.

See more: Elias–Hogancamp, On the computation of torus link homology, §4.1, pdf p. 26.
Catalogue: qt-def-triply-graded-homology-hhh-of-a-braid-word. -/
noncomputable def bas : Module.Basis (Set.powersetCard (Fin 1) 1) ℚ (⋀[ℚ]^1 (Fin 1 → ℚ)) :=
  (Pi.basisFun ℚ (Fin 1)).exteriorPower 1

/-- The one-element subset `{0}` of `Fin 1`, indexing the Koszul generator `e_1`.

See more: Elias–Hogancamp, On the computation of torus link homology, §4.1, pdf p. 26.
Catalogue: qt-def-triply-graded-homology-hhh-of-a-braid-word. -/
def s0 : Set.powersetCard (Fin 1) 1 := ⟨{0}, Finset.card_singleton 0⟩

/-- A linear form on `⋀^1 ℚ^1 ⊗ R_1`: `e_1 ⊗ r ↦ r(0)`; it detects `e_1 ⊗ 1 ≠ 0`.

See more: Elias–Hogancamp, On the computation of torus link homology, §4.1, pdf p. 26.
Catalogue: qt-def-triply-graded-homology-hhh-of-a-braid-word. -/
noncomputable def phi : ⋀[ℚ]^1 (Fin 1 → ℚ) ⊗[ℚ] reg.bimod →ₗ[ℚ] ℚ :=
  (TensorProduct.lid ℚ ℚ).toLinearMap ∘ₗ TensorProduct.map (bas.coord s0) eps

/-- The linear form `phi` takes the value `1` on `e_1 ⊗ 1`.

See more: Elias–Hogancamp, On the computation of torus link homology, §4.1, pdf p. 26.
Catalogue: qt-def-triply-graded-homology-hhh-of-a-braid-word. -/
theorem phi_gen : phi (bas s0 ⊗ₜ (show reg.bimod from (1 : R1))) = 1 := by
  change (TensorProduct.lid ℚ ℚ) (bas.coord s0 (bas s0) ⊗ₜ eps (show reg.bimod from (1 : R1))) = 1
  rw [TensorProduct.lid_tmul, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_eq_same, one_smul]
  exact map_one (SymmetricAlgebra.algebraMapInv (R := ℚ) (M := Fin 1 → ℚ))

/-- `HH^1(R_1)` is nonzero in internal degree `−2`: the Hochschild-degree-1 generator of
`P_{R1} = (1 + Q^{−2}A)/(1 − Q^2)` (pdf p. 26) sits at `Q^{−2}`. A reading with the Koszul
generators in internal degree `+2` would give `1 + Q^2 A` and nothing at `(1, −2)`.
See more: Elias–Hogancamp, On the computation of torus link homology, §4.1, pdf p. 26.
Catalogue: qt-def-hochschild-complex-hh-of-a-complex-of-soergel-bimodules. -/
theorem hh1_ne_zero : ¬ IsZero ((koszulGraded reg (-2)).homology 1) := by
  intro hz
  have hex : (koszulGraded reg (-2)).ExactAt 1 :=
    (HomologicalComplex.exactAt_iff_isZero_homology _ 1).2 hz
  have h0 : IsZero ((koszulGraded reg (-2)).X 0) := by
    have hs : Subsingleton (koszulPiece reg 0 (-2)) := by
      refine ⟨fun x y => ?_⟩
      have hle : koszulPiece reg 0 (-2) ≤ ⊥ := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨ω, m, hm, rfl⟩
        have hm' : m ∈ SymmetricAlgebra.doubledIntGrading ℚ (Fin 1 → ℚ) (-2) := by
          have h := hm
          simp only [CharP.cast_eq_zero, mul_zero, add_zero] at h
          exact h
        rw [grading_neg] at hm'
        have hm0 : m = 0 := (Submodule.mem_bot (R := ℚ) (M := R1) (x := show R1 from m)).1 hm'
        rw [hm0, TensorProduct.tmul_zero]
        exact Submodule.zero_mem _
      exact Subtype.ext (((Submodule.mem_bot ℚ).1 (hle x.2)).trans
        ((Submodule.mem_bot ℚ).1 (hle y.2)).symm)
    exact ModuleCat.isZero_of_subsingleton (ModuleCat.of ℚ (koszulPiece reg 0 (-2)))
  have h2 : IsZero ((koszulGraded reg (-2)).X 2) := isZero_koszulGraded_X (by norm_num) reg (-2)
  have hf : ((koszulGraded reg (-2)).sc 1).f = 0 := by
    change (koszulGraded reg (-2)).d ((ComplexShape.up ℕ).prev 1) 1 = 0
    rw [show (ComplexShape.up ℕ).prev 1 = 0 from CochainComplex.prev_nat_succ 0]
    exact h0.eq_of_src _ _
  have hg : ((koszulGraded reg (-2)).sc 1).g = 0 := by
    change (koszulGraded reg (-2)).d 1 ((ComplexShape.up ℕ).next 1) = 0
    rw [show (ComplexShape.up ℕ).next 1 = 2 from CochainComplex.next ℕ 1]
    exact h2.eq_of_tgt _ _
  have hX1 := hex.isZero_X₂ hf hg
  have hsub : Subsingleton (koszulPiece reg 1 (-2)) :=
    (ModuleCat.isZero_iff_subsingleton.1 hX1)
  have hmem : bas s0 ⊗ₜ (show reg.bimod from (1 : R1)) ∈ koszulPiece reg 1 (-2) :=
    Submodule.subset_span ⟨_, _, by
      change (1 : R1) ∈ SymmetricAlgebra.doubledIntGrading ℚ (Fin 1 → ℚ) (-2 + 2 * ((1 : ℕ) : ℤ))
      exact (SetLike.GradedOne.one_mem :
        (1 : R1) ∈ SymmetricAlgebra.doubledIntGrading ℚ (Fin 1 → ℚ) 0), rfl⟩
  have hz' := congrArg Subtype.val (hsub.elim ⟨_, hmem⟩ 0)
  have h1 := phi_gen
  rw [show bas s0 ⊗ₜ (show reg.bimod from (1 : R1)) = 0 from hz', map_zero] at h1
  exact zero_ne_one h1

/-- The zero graded `R_1`-bimodule.

See more: Elias–Hogancamp, On the computation of torus link homology, §2.4, pdf p. 17.
Catalogue: qt-def-triply-graded-homology-hhh-of-a-braid-word. -/
noncomputable abbrev zeroBim : Bim 1 where
  bimod := ModuleCat.of (R1 ⊗[ℚ] R1ᵐᵒᵖ) PUnit
  grading _ := ⊥
  isGrading :=
    { isInternal := ⟨fun _ _ _ => DFinsupp.ext fun _ => Subsingleton.elim _ _,
        fun _ => ⟨DFinsupp.mk ∅ fun _ => ⟨0, Subsingleton.elim _ _⟩, Subsingleton.elim _ _⟩⟩
      left_mem := fun _ _ => (AddSubgroup.mem_bot).2 (Subsingleton.elim _ _)
      right_mem := fun _ _ => (AddSubgroup.mem_bot).2 (Subsingleton.elim _ _) }

/-- The zero graded bimodule is a zero object.

See more: Elias–Hogancamp, On the computation of torus link homology, §2.4, pdf p. 17.
Catalogue: qt-def-triply-graded-homology-hhh-of-a-braid-word. -/
theorem isZero_zeroBim : IsZero zeroBim := by
  refine ⟨fun Y => ⟨⟨⟨0⟩, fun f => ?_⟩⟩, fun Y => ⟨⟨⟨0⟩, fun f => ?_⟩⟩⟩
  · exact GradedBimodule.Hom.ext (ModuleCat.hom_ext (LinearMap.ext fun x => by
      rw [Subsingleton.elim x 0, map_zero, map_zero]))
  · exact GradedBimodule.Hom.ext (ModuleCat.hom_ext (LinearMap.ext fun _ =>
      Subsingleton.elim (α := PUnit) _ _))

/-- Graded `R_1`-bimodules have a zero object. A local instance.

See more: Elias–Hogancamp, On the computation of torus link homology, §2.4, pdf p. 17.
Catalogue: qt-def-triply-graded-homology-hhh-of-a-braid-word. -/
theorem hasZeroObject : Limits.HasZeroObject (Bim 1) := ⟨⟨zeroBim, isZero_zeroBim⟩⟩

attribute [local instance] hasZeroObject

/-- A zero graded bimodule has a trivial underlying module.

See more: Elias–Hogancamp, On the computation of torus link homology, §2.4, pdf p. 17.
Catalogue: qt-def-triply-graded-homology-hhh-of-a-braid-word. -/
theorem subsingleton_of_isZero {n : ℕ} {M : Bim n} (hM : IsZero M) : Subsingleton M.bimod :=
  ⟨fun x y => by
    have h := congrArg (fun f : M ⟶ M => f.hom.hom) (hM.eq_of_src (𝟙 M) 0)
    have hx : x = 0 := LinearMap.congr_fun h x
    have hy : y = 0 := LinearMap.congr_fun h y
    rw [hx, hy]⟩

/-- The Koszul terms of a zero graded bimodule are zero.

See more: Elias–Hogancamp, On the computation of torus link homology, §4.1, pdf p. 26.
Catalogue: qt-def-triply-graded-homology-hhh-of-a-braid-word. -/
theorem isZero_koszulGraded_X_of_isZero {n : ℕ} {M : Bim n} (hM : IsZero M) (e : ℤ) (p : ℕ) :
    IsZero ((koszulGraded M e).X p) := by
  have := subsingleton_of_isZero hM
  have h0 : ∀ x : TensorProduct ℚ (⋀[ℚ]^p (Fin n → ℚ)) M.bimod, x = 0 := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => rfl
    | tmul ω m => rw [Subsingleton.elim m 0, TensorProduct.tmul_zero]
    | add x z hx hz => rw [hx, hz, add_zero]
  have hp : Subsingleton (koszulPiece M p e) :=
    ⟨fun x y => Subtype.ext ((h0 x.1).trans (h0 y.1).symm)⟩
  exact ModuleCat.isZero_of_subsingleton (ModuleCat.of ℚ (koszulPiece M p e))

/-- The complex with `R_1` in homological degree `0` and zero elsewhere.

See more: Elias–Hogancamp, On the computation of torus link homology, §4.1, pdf p. 26.
Catalogue: qt-def-triply-graded-homology-hhh-of-a-braid-word. -/
noncomputable abbrev singleR1 : CochainComplex (Bim 1) ℤ :=
  (CochainComplex.singleFunctor (Bim 1) 0).obj reg

/-- The term of `HH(R_1)` in a homological degree `j ≠ 0` is zero.

See more: Elias–Hogancamp, On the computation of torus link homology, §4.1, pdf pp. 25–26.
Catalogue: qt-def-triply-graded-homology-hhh-of-a-braid-word. -/
theorem isZero_HH_singleR1_X {j : ℤ} (hj : j ≠ 0) (k : ℕ) (e : ℤ) :
    IsZero ((HH 1 singleR1 0 0 k e).X j) :=
  ShortComplex.isZero_homology_of_isZero_X₂ ((koszulGraded (singleR1.X j) e).sc k)
    (isZero_koszulGraded_X_of_isZero
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 reg j hj) e k)

end TriplyGraded.Sanity
