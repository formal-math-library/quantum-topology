import Canon.RepresentationTheory.GeometricLanglands.Relative
import Canon.AlgebraicGeometry.Group.Reductive.Pinning.GL2
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.RingTheory.Derivation.Lie

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory

namespace RelativeSanity

section Dimension

open HopfAlgebra ReductivePinningSanity.GL2

/-- `dim GL₂ = 4`: rank `2` plus the two roots `±α`. -/
theorem dim_gl2 : (gl2Split (k := ℚ)).dim = 4 := by
  have h1 : Module.finrank ℤ XG = 2 := by
    rw [Module.finrank_eq_card_basis (Module.Basis.finTwoProd ℤ).dualBasis, Fintype.card_fin]
  have h2 : Nat.card (gl2Split (k := ℚ)).roots = 2 := by
    rw [SplitReductiveGroup.roots,
      Nat.card_range_of_injective (gl2Split (k := ℚ)).rootDatum.root.injective]
    simp
  simp only [SplitReductiveGroup.dim, h1, h2]

/-- `dim B = 3` for the upper triangular Borel of `GL₂`: rank `2` plus the one positive root. -/
theorem dimBorel_gl2 : (gl2Split (k := ℚ)).dimBorel gl2Base = 3 := by
  have h1 : Module.finrank ℤ XG = 2 := by
    rw [Module.finrank_eq_card_basis (Module.Basis.finTwoProd ℤ).dualBasis, Fintype.card_fin]
  have h2 : Nat.card {i // gl2Base.IsPos i} = 1 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight gl2Base_isPos_iff)]
    simp
  show Module.finrank ℤ XG + Nat.card {i // gl2Base.IsPos i} = 3
  rw [h1, h2]

variable {k : Type*} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X]
  [Module.Finite ℤ Y] (G : SplitReductiveGroup k H ι X Y) (b : G.rootDatum.Base)

/-- For a split torus (no roots) `B = G = T`: `dim B = dim G = rank X^*(T)`. -/
theorem dimBorel_eq_dim_of_isEmpty [IsEmpty ι] :
    G.dimBorel b = Module.finrank ℤ X ∧ G.dim = Module.finrank ℤ X := by
  simp [SplitReductiveGroup.dimBorel, SplitReductiveGroup.dim, SplitReductiveGroup.roots,
    Set.range_eq_empty]

/-- `b ≤ g`: the Borel subgroup is no bigger than `G` (`g - b = |Φ⁺| = dim U`). -/
theorem dimBorel_le_dim : G.dimBorel b ≤ G.dim := by
  unfold SplitReductiveGroup.dimBorel SplitReductiveGroup.dim SplitReductiveGroup.roots
  rw [Nat.card_range_of_injective G.rootDatum.root.injective]
  have := Finite.card_subtype_le (fun i => b.IsPos i)
  omega

end Dimension

section Polarized

open AlgebraicGeometry

variable {M c a : Scheme.{u}} (μ : M ⟶ c) (π : a ⟶ c)

/-- If `a* → c*` is an isomorphism then `M̂ ≅ M`. -/
theorem polarizedCotangentBundle_iso_of_isIso [IsIso π] :
    Nonempty (polarizedCotangentBundle μ π ≅ M) :=
  ⟨asIso (pullback.fst μ π)⟩

/-- For `M = c*` with the identity moment map, `M̂ ≅ a*`. -/
theorem polarizedCotangentBundle_id : Nonempty (polarizedCotangentBundle (𝟙 c) π ≅ a) :=
  ⟨asIso (pullback.snd (𝟙 c) π)⟩

/-- `T`-points of `M̂` are pairs of `T`-points of `M` and `a*` with the same image in `c*`. -/
theorem polarizedCotangentBundle_homEquiv (T : Scheme.{u}) :
    Nonempty ((T ⟶ polarizedCotangentBundle μ π) ≃
      {fg : (T ⟶ M) × (T ⟶ a) // fg.1 ≫ μ = fg.2 ≫ π}) :=
  ⟨{ toFun := fun h => ⟨(h ≫ pullback.fst μ π, h ≫ pullback.snd μ π), by
        simp only [Category.assoc, pullback.condition]⟩
     invFun := fun fg => pullback.lift fg.1.1 fg.1.2 fg.2
     left_inv := fun h => by
       apply pullback.hom_ext
       exacts [pullback.lift_fst _ _ _, pullback.lift_snd _ _ _]
     right_inv := fun fg => Subtype.ext (Prod.ext (pullback.lift_fst _ _ _)
       (pullback.lift_snd _ _ _)) }⟩

end Polarized

section AlgebraΓ

open AlgebraicGeometry

/-- On an affine `X` over `Spec k` (any commutative ring `k`, as a `CommRingCat`) the scoped
`k`-algebra structure `Scheme.algebraΓ` on `Γ(X, ⊤)` has the same `algebraMap` as Mathlib's
`Algebra k Γ(X, ⊤)`, which is built through `X ≅ Spec Γ(X, ⊤)`. The two are not
definitionally equal. -/
theorem algebraMap_algebraΓ_eq {k : CommRingCat.{u}} (X : Scheme.{u}) [X.Over (Spec k)]
    [IsAffine X] :
    @algebraMap k Γ(X, ⊤) _ _ (@Scheme.algebraΓ k _ X ‹_› ⊤) = algebraMap k Γ(X, ⊤) := by
  have h : (Spec.fullyFaithful.preimage (X.isoSpec.inv ≫ X ↘ Spec k)).unop =
      (Scheme.ΓSpecIso k).inv ≫ (X ↘ Spec k).appLE ⊤ ⊤ le_top := by
    apply Spec.map_injective
    have e : (X ↘ Spec k).appLE ⊤ ⊤ le_top = (X ↘ Spec k).appTop := by
      simp [Scheme.Hom.appLE]
      rfl
    rw [Spec.map_preimage_unop, e, Spec.map_comp, ← Scheme.isoSpec_Spec_inv,
      Scheme.isoSpec_inv_naturality]
  rw [algebraMap_presheafObj, h]
  rfl

end AlgebraΓ

section Integrable

open MvPolynomial AlgebraicGeometry
open scoped AlgebraicGeometry.Scheme

/-- Mixed partial derivatives commute. -/
lemma pderiv_comm {σ : Type*} (i j : σ) (f : MvPolynomial σ ℚ) :
    pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
  classical
  have hc : ∀ (m : σ) (q : Prop) [Decidable q],
      pderiv m (if q then (1 : MvPolynomial σ ℚ) else 0) = 0 := by
    intro m q _
    split_ifs <;> simp
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n h =>
    simp only [pderiv_mul, map_add, pderiv_X, Pi.single_apply, hc, mul_zero, add_zero, h]
    ring

/-- A renamed polynomial has no derivative in a variable outside the image. -/
lemma pderiv_rename_eq_zero {σ τ : Type*} (g : σ → τ) (m : τ) (hm : ∀ i, g i ≠ m)
    (p : MvPolynomial σ ℚ) : pderiv m (rename g p) = 0 := by
  classical
  apply pderiv_eq_zero_of_notMem_vars
  intro h
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (vars_rename g p h)
  exact hm i hi

/-- The coordinate ring `ℚ[x₁, y₁, x₂, y₂]` of `T*𝔸²`. -/
abbrev R4 := MvPolynomial (Fin 4) ℚ

/-- The Darboux bracket on `ℚ[x₁, y₁, x₂, y₂]`. -/
def darbouxFun (f g : R4) : R4 :=
  pderiv 0 f * pderiv 1 g - pderiv 1 f * pderiv 0 g +
    (pderiv 2 f * pderiv 3 g - pderiv 3 f * pderiv 2 g)

/-- The Darboux Poisson bracket of `T*𝔸²`. -/
def darboux : PoissonAlgebra ℚ R4 where
  bracket := LinearMap.mk₂ ℚ darbouxFun
    (fun f f' g => by simp only [darbouxFun, map_add]; ring)
    (fun c f g => by simp only [darbouxFun, smul_eq_C_mul, pderiv_C_mul]; ring)
    (fun f g g' => by simp only [darbouxFun, map_add]; ring)
    (fun c f g => by simp only [darbouxFun, smul_eq_C_mul, pderiv_C_mul]; ring)
  bracket_self f := by simp only [LinearMap.mk₂_apply, darbouxFun]; ring
  leibniz f g h := by simp only [LinearMap.mk₂_apply, darbouxFun, pderiv_mul]; ring
  jacobi f g h := by
    simp only [LinearMap.mk₂_apply]
    simp only [darbouxFun, pderiv_mul, map_add, map_sub,
      pderiv_comm (σ := Fin 4) 1 0, pderiv_comm (σ := Fin 4) 2 0, pderiv_comm (σ := Fin 4) 3 0,
      pderiv_comm (σ := Fin 4) 2 1, pderiv_comm (σ := Fin 4) 3 1, pderiv_comm (σ := Fin 4) 3 2]
    ring

/-- Darboux criterion: a Poisson bracket on a `k`-algebra generated by `s₀, s₁, s₂, s₃` with
`{s₀, s₁} = {s₂, s₃} = 1` and the other brackets of generators zero is nondegenerate. -/
theorem nondegenerate_of_darboux {k S : Type*} [CommRing k] [CommRing S] [Algebra k S]
    (P : PoissonAlgebra k S) (s : Fin 4 → S) (hs : Algebra.adjoin k (Set.range s) = ⊤)
    (hP : ∀ i j, P.bracket (s i) (s j) =
      (![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, -1, 0]] : Fin 4 → Fin 4 → S) i j) :
    P.Nondegenerate := by
  classical
  set L := P.hamiltonianDerivation.liftKaehlerDifferential
  have hL : ∀ f g, L (KaehlerDifferential.D k S f) g = P.bracket f g := fun f g => by
    simp only [L, Derivation.liftKaehlerDifferential_comp_D]
    rfl
  have hspan : Submodule.span S (Set.range fun i => KaehlerDifferential.D k S (s i)) = ⊤ := by
    rw [eq_top_iff, ← KaehlerDifferential.span_range_derivation, Submodule.span_le]
    rintro _ ⟨f, rfl⟩
    have hf : f ∈ Algebra.adjoin k (Set.range s) := hs ▸ Algebra.mem_top
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact Submodule.subset_span ⟨i, rfl⟩
    | algebraMap r => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy =>
      rw [Derivation.leibniz]
      exact add_mem (Submodule.smul_mem _ _ hy) (Submodule.smul_mem _ _ hx)
  have key : ∀ (c : Fin 4 → S) j, L (∑ i, c i • KaehlerDifferential.D k S (s i)) (s j) =
      ∑ i, c i * P.bracket (s i) (s j) := by
    intro c j
    simp only [Fin.sum_univ_four, map_add, map_smul, Derivation.add_apply, Derivation.smul_apply,
      hL, smul_eq_mul]
  refine ⟨(injective_iff_map_eq_zero L).mpr fun ω hω => ?_, fun δ => ?_⟩
  · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun S).mp
      (hspan ▸ Submodule.mem_top : ω ∈ Submodule.span S _)
    have h : ∀ j, ∑ i, c i * P.bracket (s i) (s j) = 0 := fun j => by
      rw [← key, hω, Derivation.zero_apply]
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    simp only [Fin.sum_univ_four, hP] at h0 h1 h2 h3
    simp at h0 h1 h2 h3
    simp [Fin.sum_univ_four, h0, h1, h2, h3]
  · refine ⟨∑ i, ![δ (s 1), -δ (s 0), δ (s 3), -δ (s 2)] i • KaehlerDifferential.D k S (s i), ?_⟩
    refine Derivation.ext_of_adjoin_eq_top _ hs ?_
    rintro _ ⟨j, rfl⟩
    rw [key]
    fin_cases j <;> simp [Fin.sum_univ_four, hP]

section Etale

variable {k R B : Type*} [CommRing k] [CommRing R] [CommRing B] [Algebra k R] [Algebra k B]
  [Algebra R B] [IsScalarTower k R B]

/-- A `k`-derivation out of a formally unramified `R`-algebra `B` that kills `R` is zero. -/
theorem derivation_eq_zero_of_formallyUnramified [Algebra.FormallyUnramified R B]
    {M : Type*} [AddCommGroup M] [Module B M] [Module k M] [IsScalarTower k B M]
    (D : Derivation k B M) (hD : ∀ r, D (algebraMap R B r) = 0) : D = 0 := by
  have hsurj : Function.Surjective (KaehlerDifferential.mapBaseChange k R B) := by
    intro x
    have hx : x ∈ LinearMap.ker (KaehlerDifferential.map k R B B) :=
      Subsingleton.elim (α := Ω[B⁄R]) _ _
    rw [← KaehlerDifferential.range_mapBaseChange] at hx
    exact hx
  have hL : ∀ x, D.liftKaehlerDifferential x = 0 := by
    intro x
    obtain ⟨y, rfl⟩ := hsurj x
    induction y with
    | zero => simp
    | add y z hy hz => rw [map_add, map_add, hy, hz, add_zero]
    | tmul b s =>
      obtain ⟨c, rfl⟩ := KaehlerDifferential.linearCombination_surjective k R s
      rw [KaehlerDifferential.mapBaseChange_tmul, map_smul]
      induction c using Finsupp.induction_linear with
      | zero => simp
      | add c d hc hd => simp only [map_add, smul_add, hc, hd, add_zero]
      | single a r =>
        rw [Finsupp.linearCombination_single, map_smul, ← algebraMap_smul B r, map_smul,
          KaehlerDifferential.map_D, Derivation.liftKaehlerDifferential_comp_D, hD]
        simp
  ext b
  rw [← Derivation.liftKaehlerDifferential_comp_D, hL]
  rfl

/-- A `k`-derivation of `R` extends to the formally étale `R`-algebra `B`. -/
def extendDerivation [Algebra.FormallyEtale R B] (D : Derivation k R R) : Derivation k B B :=
  KaehlerDifferential.linearMapEquivDerivation k B
    ((((Algebra.linearMap R B).comp D.liftKaehlerDifferential).liftBaseChange B).comp
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k R B).symm.toLinearMap)

theorem extendDerivation_algebraMap [Algebra.FormallyEtale R B] (D : Derivation k R R) (r : R) :
    extendDerivation D (algebraMap R B r) = algebraMap R B (D r) := by
  simp [extendDerivation, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

/-- A `k`-derivation vanishing on generators `s` of `R` vanishes on `R`. -/
theorem derivation_algebraMap_eq_zero {M : Type*} [AddCommGroup M] [Module B M] [Module k M]
    [IsScalarTower k B M] {ι : Type*} (s : ι → R) (hs : Algebra.adjoin k (Set.range s) = ⊤)
    (D : Derivation k B M) (hD : ∀ i, D (algebraMap R B (s i)) = 0) (r : R) :
    D (algebraMap R B r) = 0 := by
  have hr : r ∈ Algebra.adjoin k (Set.range s) := hs ▸ Algebra.mem_top
  induction hr using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hD i
  | algebraMap c => rw [← IsScalarTower.algebraMap_apply, D.map_algebraMap]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | mul x y _ _ hx hy => rw [map_mul, D.leibniz, hx, hy, smul_zero, smul_zero, add_zero]

/-- `Ω[B⁄k]` is spanned by the differentials of generators of `R`, for `B` formally unramified
over `R`. -/
theorem span_D_eq_top [Algebra.FormallyUnramified R B] {ι : Type*} (s : ι → R)
    (hs : Algebra.adjoin k (Set.range s) = ⊤) :
    Submodule.span B (Set.range fun i => KaehlerDifferential.D k B (algebraMap R B (s i))) = ⊤ := by
  set S := Submodule.span B (Set.range fun i => KaehlerDifferential.D k B (algebraMap R B (s i)))
  have h0 := derivation_eq_zero_of_formallyUnramified (R := R) (S.mkQ.compDer
    (KaehlerDifferential.D k B)) (derivation_algebraMap_eq_zero s hs _ fun i => by
      change S.mkQ (KaehlerDifferential.D k B _) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.subset_span ⟨i, rfl⟩)
  rw [eq_top_iff, ← KaehlerDifferential.span_range_derivation, Submodule.span_le]
  rintro _ ⟨b, rfl⟩
  have := congrArg (fun D : Derivation k B (Ω[B⁄k] ⧸ S) => D b) h0
  change S.mkQ (KaehlerDifferential.D k B b) = 0 at this
  rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this

variable [Algebra.FormallyEtale R B] {B' : Type*} [CommRing B'] [Algebra k B'] [Algebra R B']
  [IsScalarTower k R B'] [Algebra.FormallyEtale R B']

/-- Extension of derivations commutes with `R`-algebra maps of formally étale `R`-algebras. -/
theorem map_extendDerivation (ρ : B →ₐ[R] B') (D : Derivation k R R) (b : B) :
    ρ (extendDerivation D b) = extendDerivation D (ρ b) := by
  let _ : Algebra B B' := ρ.toRingHom.toAlgebra
  have : IsScalarTower k B B' := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k R B, IsScalarTower.algebraMap_apply k R B',
      RingHom.algebraMap_toAlgebra]
    exact (ρ.commutes _).symm
  let D₁ : Derivation k B B' := (Algebra.linearMap B B').compDer (extendDerivation D)
  let D₂ : Derivation k B B' := (extendDerivation (B := B') D).compAlgebraMap B
  have h := derivation_eq_zero_of_formallyUnramified (R := R) (D₁ - D₂) fun r => by
    change ρ (extendDerivation D (algebraMap R B r)) -
      extendDerivation D (ρ (algebraMap R B r)) = 0
    rw [extendDerivation_algebraMap, ρ.commutes, ρ.commutes, extendDerivation_algebraMap, sub_self]
  exact sub_eq_zero.mp (congrArg (fun D : Derivation k B B' => D b) h)

end Etale

section Darboux

variable {k B : Type*} [CommRing k] [CommRing B] [Algebra k B]

/-- `{f, g} = D₀f D₁g − D₁f D₀g + D₂f D₃g − D₃f D₂g` for derivations `D₀, …, D₃`. -/
def darbouxOfFun (D : Fin 4 → Derivation k B B) (f g : B) : B :=
  D 0 f * D 1 g - D 1 f * D 0 g + (D 2 f * D 3 g - D 3 f * D 2 g)

/-- The Darboux bracket of four pairwise commuting derivations. -/
def darbouxOf (D : Fin 4 → Derivation k B B) (hc : ∀ i j b, D i (D j b) = D j (D i b)) :
    PoissonAlgebra k B where
  bracket := LinearMap.mk₂ k (darbouxOfFun D)
    (fun f f' g => by simp only [darbouxOfFun, map_add]; ring)
    (fun c f g => by
      simp only [darbouxOfFun, Algebra.smul_def, Derivation.leibniz, Derivation.map_algebraMap,
        Algebra.algebraMap_self, RingHom.id_apply]
      ring)
    (fun f g g' => by simp only [darbouxOfFun, map_add]; ring)
    (fun c f g => by
      simp only [darbouxOfFun, Algebra.smul_def, Derivation.leibniz, Derivation.map_algebraMap,
        Algebra.algebraMap_self, RingHom.id_apply]
      ring)
  bracket_self f := by simp only [LinearMap.mk₂_apply, darbouxOfFun]; ring
  leibniz f g h := by
    simp only [LinearMap.mk₂_apply, darbouxOfFun, Derivation.leibniz, smul_eq_mul]; ring
  jacobi f g h := by
    simp only [LinearMap.mk₂_apply]
    simp only [darbouxOfFun, Derivation.leibniz, smul_eq_mul, map_add,
      map_sub, hc 1 0, hc 2 0, hc 3 0, hc 2 1, hc 3 1, hc 3 2]
    ring

theorem darbouxOf_bracket (D : Fin 4 → Derivation k B B) (hc) (f g : B) :
    (darbouxOf D hc).bracket f g = darbouxOfFun D f g := rfl

/-- Darboux criterion: a Poisson bracket with `{s₀, s₁} = {s₂, s₃} = 1`, the other brackets of
the `sᵢ` zero, `Ω[S⁄k]` spanned by the `dsᵢ` and derivations determined by their values on the
`sᵢ`, is nondegenerate. -/
theorem nondegenerate_of_darboux_of_span {S : Type*} [CommRing S] [Algebra k S]
    (P : PoissonAlgebra k S) (s : Fin 4 → S)
    (hspan : Submodule.span S (Set.range fun i => KaehlerDifferential.D k S (s i)) = ⊤)
    (hext : ∀ δ : Derivation k S S, (∀ i, δ (s i) = 0) → δ = 0)
    (hP : ∀ i j, P.bracket (s i) (s j) =
      (![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, -1, 0]] : Fin 4 → Fin 4 → S) i j) :
    P.Nondegenerate := by
  classical
  set L := P.hamiltonianDerivation.liftKaehlerDifferential
  have hL : ∀ f g, L (KaehlerDifferential.D k S f) g = P.bracket f g := fun f g => by
    simp only [L, Derivation.liftKaehlerDifferential_comp_D]
    rfl
  have key : ∀ (c : Fin 4 → S) j, L (∑ i, c i • KaehlerDifferential.D k S (s i)) (s j) =
      ∑ i, c i * P.bracket (s i) (s j) := by
    intro c j
    simp only [Fin.sum_univ_four, map_add, map_smul, Derivation.add_apply, Derivation.smul_apply,
      hL, smul_eq_mul]
  refine ⟨(injective_iff_map_eq_zero L).mpr fun ω hω => ?_, fun δ => ?_⟩
  · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun S).mp
      (hspan ▸ Submodule.mem_top : ω ∈ Submodule.span S _)
    have h : ∀ j, ∑ i, c i * P.bracket (s i) (s j) = 0 := fun j => by
      rw [← key, hω, Derivation.zero_apply]
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    simp only [Fin.sum_univ_four, hP] at h0 h1 h2 h3
    simp at h0 h1 h2 h3
    simp [Fin.sum_univ_four, h0, h1, h2, h3]
  · refine ⟨∑ i, ![δ (s 1), -δ (s 0), δ (s 3), -δ (s 2)] i • KaehlerDifferential.D k S (s i),
      sub_eq_zero.mp (hext _ fun j => ?_)⟩
    rw [Derivation.sub_apply, key, sub_eq_zero]
    fin_cases j <;> simp [Fin.sum_univ_four, hP]

/-- The two-variable Darboux criterion: `{s₀, s₁} = 1`. -/
theorem nondegenerate_of_darboux₂ {S : Type*} [CommRing S] [Algebra k S]
    (P : PoissonAlgebra k S) (s : Fin 2 → S)
    (hspan : Submodule.span S (Set.range fun i => KaehlerDifferential.D k S (s i)) = ⊤)
    (hext : ∀ δ : Derivation k S S, (∀ i, δ (s i) = 0) → δ = 0)
    (hP : ∀ i j, P.bracket (s i) (s j) = (![![0, 1], ![-1, 0]] : Fin 2 → Fin 2 → S) i j) :
    P.Nondegenerate := by
  classical
  set L := P.hamiltonianDerivation.liftKaehlerDifferential
  have hL : ∀ f g, L (KaehlerDifferential.D k S f) g = P.bracket f g := fun f g => by
    simp only [L, Derivation.liftKaehlerDifferential_comp_D]
    rfl
  have key : ∀ (c : Fin 2 → S) j, L (∑ i, c i • KaehlerDifferential.D k S (s i)) (s j) =
      ∑ i, c i * P.bracket (s i) (s j) := by
    intro c j
    simp only [Fin.sum_univ_two, map_add, map_smul, Derivation.add_apply, Derivation.smul_apply,
      hL, smul_eq_mul]
  refine ⟨(injective_iff_map_eq_zero L).mpr fun ω hω => ?_, fun δ => ?_⟩
  · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun S).mp
      (hspan ▸ Submodule.mem_top : ω ∈ Submodule.span S _)
    have h : ∀ j, ∑ i, c i * P.bracket (s i) (s j) = 0 := fun j => by
      rw [← key, hω, Derivation.zero_apply]
    have h0 := h 0
    have h1 := h 1
    simp only [Fin.sum_univ_two, hP] at h0 h1
    simp at h0 h1
    simp [Fin.sum_univ_two, h0, h1]
  · refine ⟨∑ i, ![δ (s 1), -δ (s 0)] i • KaehlerDifferential.D k S (s i),
      sub_eq_zero.mp (hext _ fun j => ?_)⟩
    rw [Derivation.sub_apply, key, sub_eq_zero]
    fin_cases j <;> simp [Fin.sum_univ_two, hP]

end Darboux

section Coordinates

variable {σ : Type} (B : Type*) [CommRing B] [Algebra ℚ B] [Algebra (MvPolynomial σ ℚ) B]
  [IsScalarTower ℚ (MvPolynomial σ ℚ) B] [Algebra.FormallyEtale (MvPolynomial σ ℚ) B]

/-- `∂/∂xᵢ` on a formally étale `ℚ[σ]`-algebra (the extension of `pderiv i`). -/
def coordDeriv (i : σ) : Derivation ℚ B B := extendDerivation (pderiv i)

theorem coordDeriv_algebraMap (i : σ) (p : MvPolynomial σ ℚ) :
    coordDeriv B i (algebraMap _ B p) = algebraMap _ B (pderiv i p) :=
  extendDerivation_algebraMap _ _

theorem coordDeriv_comm (i j : σ) (b : B) :
    coordDeriv B i (coordDeriv B j b) = coordDeriv B j (coordDeriv B i b) := by
  have h := derivation_eq_zero_of_formallyUnramified (R := MvPolynomial σ ℚ)
    ⁅coordDeriv B i, coordDeriv B j⁆ fun p => by
      rw [Derivation.commutator_apply, coordDeriv_algebraMap, coordDeriv_algebraMap,
        coordDeriv_algebraMap, coordDeriv_algebraMap, pderiv_comm, sub_self]
  have := congrArg (fun D : Derivation ℚ B B => D b) h
  simpa only [Derivation.commutator_apply, Derivation.zero_apply, sub_eq_zero] using this

theorem map_coordDeriv {B' : Type*} [CommRing B'] [Algebra ℚ B'] [Algebra (MvPolynomial σ ℚ) B']
    [IsScalarTower ℚ (MvPolynomial σ ℚ) B'] [Algebra.FormallyEtale (MvPolynomial σ ℚ) B']
    (ρ : B →ₐ[MvPolynomial σ ℚ] B') (i : σ) (b : B) :
    ρ (coordDeriv B i b) = coordDeriv B' i (ρ b) :=
  map_extendDerivation ρ _ b

/-- `Ω[B⁄ℚ]` is spanned by the `dxᵢ`, and derivations are determined by their values on the
`xᵢ`. -/
theorem span_coord_eq_top :
    Submodule.span B (Set.range fun i : σ =>
      KaehlerDifferential.D ℚ B (algebraMap (MvPolynomial σ ℚ) B (X i))) = ⊤ :=
  span_D_eq_top X (adjoin_range_X)

theorem derivation_eq_zero_of_coord (δ : Derivation ℚ B B)
    (hδ : ∀ i, δ (algebraMap (MvPolynomial σ ℚ) B (X i)) = 0) : δ = 0 :=
  derivation_eq_zero_of_formallyUnramified (R := MvPolynomial σ ℚ) δ
    (derivation_algebraMap_eq_zero X (adjoin_range_X) δ hδ)

end Coordinates

section EtaleDarboux

variable (B : Type*) [CommRing B] [Algebra ℚ B] [Algebra R4 B] [IsScalarTower ℚ R4 B]
  [Algebra.FormallyEtale R4 B]

/-- The Darboux bracket on a formally étale `ℚ[x₁, y₁, x₂, y₂]`-algebra. -/
def etaleDarboux : PoissonAlgebra ℚ B :=
  darbouxOf (fun i => coordDeriv B i) fun i j b => coordDeriv_comm B i j b

theorem etaleDarboux_algebraMap (p q : R4) :
    (etaleDarboux B).bracket (algebraMap R4 B p) (algebraMap R4 B q) =
      algebraMap R4 B (darbouxFun p q) := by
  simp only [etaleDarboux, darbouxOf_bracket, darbouxOfFun, coordDeriv_algebraMap, darbouxFun,
    map_add, map_sub, map_mul]

theorem etaleDarboux_nondegenerate : (etaleDarboux B).Nondegenerate :=
  nondegenerate_of_darboux_of_span _ _ (span_coord_eq_top B) (derivation_eq_zero_of_coord B)
    fun i j => by
      rw [etaleDarboux_algebraMap]
      fin_cases i <;> fin_cases j <;> simp [darbouxFun, pderiv_X]

theorem map_etaleDarboux {B' : Type*} [CommRing B'] [Algebra ℚ B'] [Algebra R4 B']
    [IsScalarTower ℚ R4 B'] [Algebra.FormallyEtale R4 B'] (ρ : B →ₐ[R4] B') (f g : B) :
    ρ ((etaleDarboux B).bracket f g) = (etaleDarboux B').bracket (ρ f) (ρ g) := by
  simp only [etaleDarboux, darbouxOf_bracket, darbouxOfFun, map_add, map_sub, map_mul,
    map_coordDeriv B ρ]

/-- The coordinate ring `ℚ[x, y]` of `𝔸²`. -/
abbrev R2 := MvPolynomial (Fin 2) ℚ

/-- The Darboux bracket `{f, g} = ∂ₓf ∂ᵧg − ∂ᵧf ∂ₓg` on `ℚ[x, y]`. -/
def darbouxFun₂ (f g : R2) : R2 := pderiv 0 f * pderiv 1 g - pderiv 1 f * pderiv 0 g

variable (C : Type*) [CommRing C] [Algebra ℚ C] [Algebra R2 C] [IsScalarTower ℚ R2 C]
  [Algebra.FormallyEtale R2 C]

/-- The Darboux bracket `dx ∧ dy` on a formally étale `ℚ[x, y]`-algebra. -/
def etaleDarboux₂ : PoissonAlgebra ℚ C :=
  darbouxOf ![coordDeriv (σ := Fin 2) C 0, coordDeriv (σ := Fin 2) C 1, 0, 0] fun i j b => by
    fin_cases i <;> fin_cases j <;> simp [coordDeriv_comm C (0 : Fin 2) 1]

theorem etaleDarboux₂_algebraMap (p q : R2) :
    (etaleDarboux₂ C).bracket (algebraMap R2 C p) (algebraMap R2 C q) =
      algebraMap R2 C (darbouxFun₂ p q) := by
  simp [etaleDarboux₂, darbouxOf_bracket, darbouxOfFun, coordDeriv_algebraMap, darbouxFun₂]

theorem etaleDarboux₂_nondegenerate : (etaleDarboux₂ C).Nondegenerate :=
  nondegenerate_of_darboux₂ _ _ (span_coord_eq_top C) (derivation_eq_zero_of_coord C)
    fun i j => by
      rw [etaleDarboux₂_algebraMap]
      fin_cases i <;> fin_cases j <;> simp [darbouxFun₂, pderiv_X]

theorem map_etaleDarboux₂ {C' : Type*} [CommRing C'] [Algebra ℚ C'] [Algebra R2 C']
    [IsScalarTower ℚ R2 C'] [Algebra.FormallyEtale R2 C'] (ρ : C →ₐ[R2] C') (f g : C) :
    ρ ((etaleDarboux₂ C).bracket f g) = (etaleDarboux₂ C').bracket (ρ f) (ρ g) := by
  simp [etaleDarboux₂, darbouxOf_bracket, darbouxOfFun, map_coordDeriv C ρ]

end EtaleDarboux

section SchemeCoordinates

variable {σ : Type} {Y : Scheme.{0}} [Y.Over (Spec (.of ℚ))]
  (F : Y ⟶ Spec (.of (MvPolynomial σ ℚ)))

/-- The coordinate functions of `F : Y ⟶ 𝔸^σ` on the open `U`: `ℚ[σ] ≅ Γ(𝔸^σ, ⊤) → Γ(Y, U)`. -/
def coord (U : Y.Opens) : MvPolynomial σ ℚ →+* Γ(Y, U) :=
  (F.appLE ⊤ U (le_top.trans_eq F.preimage_top.symm)).hom.comp
    (Scheme.ΓSpecIso (.of (MvPolynomial σ ℚ))).inv.hom

/-- For `F` étale, `ℚ[σ] → Γ(Y, U)` is étale on every affine open `U`. -/
theorem coord_etale [Etale F] (U : Y.affineOpens) : (coord F U).Etale :=
  RingHom.Etale.stableUnderComposition _ _
    (RingHom.Etale.of_bijective (Scheme.ΓSpecIso _).symm.commRingCatIsoToRingEquiv.bijective)
    (F.etale_appLE (isAffineOpen_top _) U.2 le_top)

theorem res_comp_coord {U V : Y.Opens} (h : V ≤ U) :
    (Y.presheaf.map (homOfLE h).op).hom.comp (coord F U) = coord F V := by
  simp only [coord, ← RingHom.comp_assoc, ← CommRingCat.hom_comp]
  rw [Scheme.Hom.appLE_map]

variable {F} in
/-- Over `Spec ℚ` (`F` a morphism over `Spec ℚ`), the coordinate map is a `ℚ`-algebra map. -/
theorem coord_comp_algebraMap
    (hF : F ≫ Spec.map (CommRingCat.ofHom (algebraMap ℚ (MvPolynomial σ ℚ))) =
      Y ↘ Spec (.of ℚ)) (U : Y.Opens) :
    (coord F U).comp (algebraMap ℚ _) = algebraMap ℚ Γ(Y, U) := by
  have h := congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso_inv_naturality_assoc
    (CommRingCat.ofHom (algebraMap ℚ (MvPolynomial σ ℚ))) (F.appLE ⊤ U le_top))
  change _ = ((Y ↘ Spec (.of ℚ)).appLE ⊤ U le_top).hom.comp (Scheme.ΓSpecIso (.of ℚ)).inv.hom
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom] at h
  rw [coord, h]
  simp only [← hF, Scheme.Hom.comp_appLE, CommRingCat.hom_comp]
  rfl

variable {F} in
/-- The coordinate map as a `ℚ`-algebra map. -/
def coordAlg (hF : F ≫ Spec.map (CommRingCat.ofHom (algebraMap ℚ (MvPolynomial σ ℚ))) =
      Y ↘ Spec (.of ℚ)) (U : Y.Opens) : MvPolynomial σ ℚ →ₐ[ℚ] Γ(Y, U) :=
  { coord F U with commutes' := fun c => congrArg (· c) (coord_comp_algebraMap hF U) }

theorem coordAlg_apply (hF) (U : Y.Opens) (p : MvPolynomial σ ℚ) :
    coordAlg (F := F) hF U p = coord F U p := rfl

/-- `Γ(Y, U)` as a `ℚ[σ]`-algebra through the coordinates (a local instance). -/
abbrev coordAlgebra (U : Y.Opens) : Algebra (MvPolynomial σ ℚ) Γ(Y, U) := (coord F U).toAlgebra

theorem coord_isScalarTower (hF : F ≫ Spec.map (CommRingCat.ofHom
      (algebraMap ℚ (MvPolynomial σ ℚ))) = Y ↘ Spec (.of ℚ)) (U : Y.Opens) :
    @IsScalarTower ℚ (MvPolynomial σ ℚ) Γ(Y, U) _ (coordAlgebra F U).toSMul _ :=
  letI := coordAlgebra F U
  IsScalarTower.of_algebraMap_eq' (coord_comp_algebraMap hF U).symm

theorem coord_formallyEtale [Etale F] (U : Y.affineOpens) :
    @Algebra.FormallyEtale (MvPolynomial σ ℚ) Γ(Y, U) _ _ (coordAlgebra F U) :=
  letI := coordAlgebra F U
  haveI : Algebra.Etale (MvPolynomial σ ℚ) Γ(Y, U) := coord_etale F U
  inferInstance

/-- Restriction `Γ(Y, U) → Γ(Y, V)` as a map of `ℚ[σ]`-algebras. -/
def resAlg {U V : Y.Opens} (h : V ≤ U) :
    @AlgHom (MvPolynomial σ ℚ) Γ(Y, U) Γ(Y, V) _ _ _ (coordAlgebra F U) (coordAlgebra F V) :=
  letI := coordAlgebra F U
  letI := coordAlgebra F V
  { (Y.presheaf.map (homOfLE h).op).hom with
    commutes' := fun p => congrArg (· p) (res_comp_coord F h) }

end SchemeCoordinates

section EtaleSymplectic

variable {Y : Scheme.{0}} [Y.Over (Spec (.of ℚ))]

/-- The symplectic structure of an étale `F : Y ⟶ 𝔸⁴` over `ℚ`: the Darboux bracket
`dx₁ ∧ dy₁ + dx₂ ∧ dy₂` in the coordinates of `F`, on every affine open. -/
def etaleSymplectic (F : Y ⟶ Spec (.of R4)) [Etale F]
    (hF : F ≫ Spec.map (CommRingCat.ofHom (algebraMap ℚ R4)) = Y ↘ Spec (.of ℚ)) :
    Y.SymplecticBracket ℚ where
  poisson U :=
    letI := coordAlgebra F U
    haveI := coord_isScalarTower F hF U
    haveI := coord_formallyEtale F U
    etaleDarboux Γ(Y, U)
  nondegenerate U :=
    letI := coordAlgebra F U
    haveI := coord_isScalarTower F hF U
    haveI := coord_formallyEtale F U
    etaleDarboux_nondegenerate Γ(Y, U)
  map_bracket {U V} h f g :=
    letI := coordAlgebra F U
    haveI := coord_isScalarTower F hF U
    haveI := coord_formallyEtale F U
    letI := coordAlgebra F V
    haveI := coord_isScalarTower F hF V
    haveI := coord_formallyEtale F V
    map_etaleDarboux Γ(Y, U) (resAlg F h) f g

theorem etaleSymplectic_coord (F : Y ⟶ Spec (.of R4)) [Etale F] (hF) (U : Y.affineOpens)
    (p q : R4) :
    ((etaleSymplectic F hF).poisson U).bracket (coord F U p) (coord F U q) =
      coord F U (darbouxFun p q) :=
  letI := coordAlgebra F U
  haveI := coord_isScalarTower F hF U
  haveI := coord_formallyEtale F U
  etaleDarboux_algebraMap Γ(Y, U) p q

/-- The symplectic structure `dx ∧ dy` of an étale `F : Y ⟶ 𝔸²` over `ℚ`. -/
def etaleSymplectic₂ (F : Y ⟶ Spec (.of R2)) [Etale F]
    (hF : F ≫ Spec.map (CommRingCat.ofHom (algebraMap ℚ R2)) = Y ↘ Spec (.of ℚ)) :
    Y.SymplecticBracket ℚ where
  poisson U :=
    letI := coordAlgebra F U
    haveI := coord_isScalarTower F hF U
    haveI := coord_formallyEtale F U
    etaleDarboux₂ Γ(Y, U)
  nondegenerate U :=
    letI := coordAlgebra F U
    haveI := coord_isScalarTower F hF U
    haveI := coord_formallyEtale F U
    etaleDarboux₂_nondegenerate Γ(Y, U)
  map_bracket {U V} h f g :=
    letI := coordAlgebra F U
    haveI := coord_isScalarTower F hF U
    haveI := coord_formallyEtale F U
    letI := coordAlgebra F V
    haveI := coord_isScalarTower F hF V
    haveI := coord_formallyEtale F V
    map_etaleDarboux₂ Γ(Y, U) (resAlg F h) f g

theorem etaleSymplectic₂_coord (F : Y ⟶ Spec (.of R2)) [Etale F] (hF) (U : Y.affineOpens)
    (p q : R2) :
    ((etaleSymplectic₂ F hF).poisson U).bracket (coord F U p) (coord F U q) =
      coord F U (darbouxFun₂ p q) :=
  letI := coordAlgebra F U
  haveI := coord_isScalarTower F hF U
  haveI := coord_formallyEtale F U
  etaleDarboux₂_algebraMap Γ(Y, U) p q

end EtaleSymplectic

/-- `Y = 𝔸⁴ = T*𝔸²`, a smooth affine scheme over `Spec ℚ`. -/
def Y4 : Scheme := Spec (.of R4)

instance : Y4.Over (Spec (.of ℚ)) := inferInstanceAs ((Spec (.of R4)).Over (Spec (.of ℚ)))

instance : IsAffine Y4 := inferInstanceAs (IsAffine (Spec (.of R4)))

instance : Smooth (Y4 ↘ Spec (.of ℚ)) := by
  have : Algebra.Smooth ℚ R4 := ⟨inferInstance, inferInstance⟩
  change Smooth (Spec (.of R4) ↘ Spec (.of ℚ))
  rw [specOverSpec_over, HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact RingHom.smooth_algebraMap.mpr inferInstance

/-- `Γ(𝔸⁴, 𝒪) ≅ ℚ[x₁, y₁, x₂, y₂]`. -/
def gammaEquiv : Γ(Y4, ⊤) ≃+* R4 := (Scheme.ΓSpecIso (.of R4)).commRingCatIsoToRingEquiv

/-- `(𝟙 X).appLE ⊤ ⊤ = 𝟙`. -/
lemma id_appLE_top (X : Scheme.{u}) : Scheme.Hom.appLE (𝟙 X) ⊤ ⊤ le_top = 𝟙 _ := by
  simp [Scheme.Hom.appLE]

/-- The coordinates of `𝔸⁴`: the identity `𝔸⁴ ⟶ Spec ℚ[x₁, y₁, x₂, y₂]`. -/
def F4 : Y4 ⟶ Spec (.of R4) := 𝟙 (Spec (.of R4))

instance : Etale F4 := inferInstanceAs (Etale (𝟙 (Spec (.of R4))))

theorem hF4 : F4 ≫ Spec.map (CommRingCat.ofHom (algebraMap ℚ R4)) = Y4 ↘ Spec (.of ℚ) :=
  Category.id_comp _

theorem coord_F4_top (p : R4) : coord F4 ⊤ p = gammaEquiv.symm p := by
  have h : coord F4 ⊤ = (Scheme.Hom.appLE (𝟙 (Spec (.of R4))) ⊤ ⊤ le_top).hom.comp
      (Scheme.ΓSpecIso (.of R4)).inv.hom := rfl
  rw [h, id_appLE_top]
  rfl

/-- `ℚ[x₁, y₁, x₂, y₂] ≃ Γ(𝔸⁴, 𝒪)` as `ℚ`-algebras (`Γ(𝔸⁴, 𝒪)` over `ℚ` through `𝔸⁴ ⟶ Spec ℚ`). -/
def gammaAlgEquiv : R4 ≃ₐ[ℚ] Γ(Y4, ⊤) :=
  AlgEquiv.ofRingEquiv (f := gammaEquiv.symm) fun c => by
    rw [← coord_F4_top]
    exact congrArg (· c) (coord_comp_algebraMap hF4 ⊤)

/-- The Darboux bracket on `Γ(𝔸⁴, 𝒪)`. -/
def darbouxΓ : PoissonAlgebra ℚ Γ(Y4, ⊤) where
  bracket := (darboux.bracket.compl₁₂ gammaAlgEquiv.symm.toLinearMap
    gammaAlgEquiv.symm.toLinearMap).compr₂ gammaAlgEquiv.toLinearMap
  bracket_self f := by simp [darboux.bracket_self]
  leibniz f g h := by simp [darboux.leibniz]
  jacobi f g h := by
    simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, AlgEquiv.toLinearMap_apply,
      AlgEquiv.symm_apply_apply]
    rw [darboux.jacobi, map_add]

/-- The Darboux bracket on `Γ(T*𝔸², 𝒪)` is nondegenerate (it is the bracket of the symplectic form
`dx₁ ∧ dy₁ + dx₂ ∧ dy₂`). -/
theorem darbouxΓ_nondegenerate : darbouxΓ.Nondegenerate := by
  refine nondegenerate_of_darboux darbouxΓ (fun i => gammaAlgEquiv (X i)) ?_ ?_
  · rw [Set.range_comp', ← AlgEquiv.coe_toAlgHom, ← AlgHom.map_adjoin, adjoin_range_X,
      Algebra.map_top, AlgHom.range_eq_top]
    exact gammaAlgEquiv.surjective
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [darbouxΓ, darboux, darbouxFun, pderiv_X]

/-- `ℚ[x₁, x₂] ⊆ Γ(𝔸⁴, 𝒪)`. -/
def positionAlgebra : Subalgebra ℚ Γ(Y4, ⊤) :=
  (rename ![(0 : Fin 4), 2]).range.map gammaAlgEquiv.toAlgHom

/-- `ℚ[x₁, y₁] ⊆ Γ(𝔸⁴, 𝒪)`. -/
def planeAlgebra : Subalgebra ℚ Γ(Y4, ⊤) :=
  (rename ![(0 : Fin 4), 1]).range.map gammaAlgEquiv.toAlgHom

/-- The symplectic structure `dx₁ ∧ dy₁ + dx₂ ∧ dy₂` of `T*𝔸²`: the Darboux bracket on every
affine open of `𝔸⁴`. -/
def symplecticY4 : Y4.SymplecticBracket ℚ := etaleSymplectic F4 hF4

theorem res_gammaAlgEquiv (U : Y4.Opens) (p : R4) :
    (Y4.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom (gammaAlgEquiv p) = coord F4 U p := by
  rw [← res_comp_coord F4 (le_top : U ≤ ⊤), RingHom.comp_apply, coord_F4_top]
  rfl

/-- The position functions `ℚ[x₁, x₂]` Poisson-commute for the Darboux bracket on every affine
open of `𝔸⁴`. -/
theorem positionAlgebra_bracket_eq_zero :
    ∀ f ∈ positionAlgebra, ∀ g ∈ positionAlgebra, ∀ U : Y4.affineOpens,
      (symplecticY4.poisson U).bracket
        ((Y4.presheaf.map (homOfLE (le_top : (U : Y4.Opens) ≤ ⊤)).op).hom f)
        ((Y4.presheaf.map (homOfLE (le_top : (U : Y4.Opens) ≤ ⊤)).op).hom g) = 0 := by
  intro f hf g hg U
  obtain ⟨_, hx, rfl⟩ := Subalgebra.mem_map.mp hf
  obtain ⟨p, rfl⟩ := (AlgHom.mem_range _).mp hx
  obtain ⟨_, hy, rfl⟩ := Subalgebra.mem_map.mp hg
  obtain ⟨q, rfl⟩ := (AlgHom.mem_range _).mp hy
  have h1 := pderiv_rename_eq_zero ![(0 : Fin 4), 2] 1 (by decide)
  have h3 := pderiv_rename_eq_zero ![(0 : Fin 4), 2] 3 (by decide)
  change (symplecticY4.poisson U).bracket
    ((Y4.presheaf.map (homOfLE (le_top : (U : Y4.Opens) ≤ ⊤)).op).hom (gammaAlgEquiv _))
    ((Y4.presheaf.map (homOfLE (le_top : (U : Y4.Opens) ≤ ⊤)).op).hom (gammaAlgEquiv _)) = 0
  rw [res_gammaAlgEquiv, res_gammaAlgEquiv, symplecticY4, etaleSymplectic_coord]
  simp [darbouxFun, h1, h3]

/-- `2 · dim ℚ[x₁, x₂] = 4 = dim 𝔸⁴`. -/
theorem two_mul_ringKrullDim_positionAlgebra :
    2 * ringKrullDim positionAlgebra = topologicalKrullDim Y4 := by
  have hA : ringKrullDim positionAlgebra = ringKrullDim (MvPolynomial (Fin 2) ℚ) :=
    (ringKrullDim_eq_of_ringEquiv ((AlgEquiv.ofInjective _
      (rename_injective _ (by decide))).trans (Subalgebra.equivMapOfInjective _
        gammaAlgEquiv.toAlgHom gammaAlgEquiv.injective)).toRingEquiv).symm
  have hY : topologicalKrullDim Y4 = ringKrullDim R4 :=
    PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim R4
  rw [hA, hY, MvPolynomial.ringKrullDim_of_isNoetherianRing,
    MvPolynomial.ringKrullDim_of_isNoetherianRing,
    ringKrullDim_eq_zero_of_isField (Field.toIsField ℚ)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin, zero_add]
  rfl

/-- The classical completely integrable system `ℚ[x₁, x₂] ⊆ Γ(T*𝔸², 𝒪)` of position functions
for the Darboux bracket (the Lagrangian fibration `T*𝔸² → 𝔸²`). -/
def positionSystem : Y4.CompletelyIntegrableSystem symplecticY4 where
  subalgebra := positionAlgebra
  bracket_eq_zero := positionAlgebra_bracket_eq_zero
  two_mul_dim := two_mul_ringKrullDim_positionAlgebra

/-- On `T*𝔸²` the position functions `ℚ[x₁, x₂]` form a classical completely integrable system:
they Poisson-commute on every affine open and `2 · dim ℚ[x₁, x₂] = 4 = dim 𝔸⁴`. The structure
is built here (not taken from `positionSystem`), so the dimension field is checked by this
proposition. -/
theorem exists_completelyIntegrableSystem_position :
    ∃ S : Y4.CompletelyIntegrableSystem symplecticY4, S.subalgebra = positionAlgebra :=
  ⟨{ subalgebra := positionAlgebra
     bracket_eq_zero := positionAlgebra_bracket_eq_zero
     two_mul_dim := two_mul_ringKrullDim_positionAlgebra }, rfl⟩

/-- On `T*𝔸²`, `ℚ[x₁, y₁]` has the right dimension (`2 · 2 = 4`) but is not a completely
integrable system: `{x₁, y₁} = 1 ≠ 0` on the affine open `𝔸⁴`. -/
theorem not_exists_completelyIntegrableSystem_plane :
    ¬ ∃ S : Y4.CompletelyIntegrableSystem symplecticY4, S.subalgebra = planeAlgebra := by
  rintro ⟨S, hS⟩
  have hx : gammaAlgEquiv (X 0) ∈ S.subalgebra := by
    rw [hS]; exact Subalgebra.mem_map.mpr ⟨X 0, (AlgHom.mem_range _).mpr ⟨X 0, by simp⟩, rfl⟩
  have hy : gammaAlgEquiv (X 1) ∈ S.subalgebra := by
    rw [hS]; exact Subalgebra.mem_map.mpr ⟨X 1, (AlgHom.mem_range _).mpr ⟨X 1, by simp⟩, rfl⟩
  have h := S.bracket_eq_zero _ hx _ hy ⟨⊤, isAffineOpen_top Y4⟩
  rw [res_gammaAlgEquiv, res_gammaAlgEquiv, symplecticY4, etaleSymplectic_coord] at h
  have h' : darbouxFun (X 0) (X 1) = (1 : R4) := by simp [darbouxFun, pderiv_X]
  rw [h'] at h
  change coord F4 ⊤ 1 = 0 at h
  rw [coord_F4_top] at h
  simpa using congrArg gammaEquiv h

/-- The definition before the local reading of the symplectic structure: on an affine `Y`, one
nondegenerate Poisson bracket `P` on `Γ(Y, 𝒪_Y)`, and `A_cl` Poisson-commutative for `P`. -/
structure AffineCompletelyIntegrableSystem {k : Type u} [Field k] (Y : Scheme.{u})
    [Y.Over (Spec (.of k))] [IsAffine Y] [Smooth (Y ↘ Spec (.of k))]
    (P : PoissonAlgebra k Γ(Y, ⊤)) (hP : P.Nondegenerate) where
  /-- The algebra `A_cl` of conserved quantities. -/
  subalgebra : Subalgebra k Γ(Y, ⊤)
  /-- `A_cl` is Poisson-commutative. -/
  bracket_eq_zero : ∀ f ∈ subalgebra, ∀ g ∈ subalgebra, P.bracket f g = 0
  /-- `2 · dim A_cl = dim Y`. -/
  two_mul_dim : 2 * ringKrullDim subalgebra = topologicalKrullDim Y

/-- The affine open `⊤` of an affine scheme. -/
abbrev topAffine (Y : Scheme.{u}) [IsAffine Y] : Y.affineOpens := ⟨⊤, isAffineOpen_top Y⟩

/-- On an affine `Y` the definition agrees with the affine one for the bracket `ω` puts on
`Γ(Y, 𝒪_Y)`: a subalgebra is a completely integrable system for `ω` if and only if it is one
for the single bracket on the affine open `Y` (restriction to smaller affine opens preserves
the bracket, so commuting on `Y` is commuting on every affine open). -/
theorem completelyIntegrableSystem_iff_affine {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}}
    [Y.Over (Spec (.of k))] [IsAffine Y] [Smooth (Y ↘ Spec (.of k))]
    (ω : Y.SymplecticBracket k) (A : Subalgebra k Γ(Y, ⊤)) :
    (∃ S : Y.CompletelyIntegrableSystem ω, S.subalgebra = A) ↔
      ∃ S : AffineCompletelyIntegrableSystem Y (ω.poisson (topAffine Y))
        (ω.nondegenerate (topAffine Y)), S.subalgebra = A := by
  constructor
  · rintro ⟨S, rfl⟩
    refine ⟨⟨S.subalgebra, fun f hf g hg => ?_, S.two_mul_dim⟩, rfl⟩
    have h := S.bracket_eq_zero f hf g hg (topAffine Y)
    have e : homOfLE (le_top : ((topAffine Y : Y.affineOpens) : Y.Opens) ≤ ⊤) = 𝟙 _ :=
      Subsingleton.elim _ _
    rw [e, op_id, Y.presheaf.map_id] at h
    simpa only [CommRingCat.hom_id, RingHom.id_apply] using h
  · rintro ⟨S, rfl⟩
    refine ⟨⟨S.subalgebra, fun f hf g hg U => ?_, S.two_mul_dim⟩, rfl⟩
    have h := ω.map_bracket (U := topAffine Y) (V := U) le_top f g
    rw [S.bracket_eq_zero f hf g hg, map_zero] at h
    exact h.symm

/-- Degenerate case: a smooth symplectic `Y` of odd dimension `2n + 1` (for instance `𝔸¹`) carries
no classical completely integrable system, since `2 · dim A_cl = 2n + 1` has no solution. -/
theorem isEmpty_completelyIntegrableSystem_of_odd {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}}
    [Y.Over (Spec (.of k))] [Smooth (Y ↘ Spec (.of k))] (ω : Y.SymplecticBracket k)
    (n : ℕ) (hY : topologicalKrullDim Y = ((2 * n + 1 : ℕ) : ℕ∞)) :
    IsEmpty (Y.CompletelyIntegrableSystem ω) := by
  refine ⟨fun S => ?_⟩
  have h := S.two_mul_dim
  rw [hY] at h
  generalize ringKrullDim S.subalgebra = d at h
  induction d using WithBot.recBotCoe with
  | bot =>
    rw [WithBot.mul_bot two_ne_zero] at h
    exact WithBot.bot_ne_coe h
  | coe e =>
    have h' : 2 * e = ((2 * n + 1 : ℕ) : ℕ∞) :=
      WithBot.coe_injective (by rw [WithBot.coe_mul]; exact h)
    induction e using ENat.recTopCoe with
    | top =>
      exact ENat.top_ne_natCast _ ((ENat.mul_top two_ne_zero).symm.trans h')
    | coe m =>
      have : 2 * m = 2 * n + 1 := by exact_mod_cast h'
      omega

/-- The zero bracket `{f, g} = 0` on a commutative `k`-algebra `R`: a Poisson bracket, but not the
bracket of a symplectic form unless `Ω[R⁄k] = 0`. -/
def zeroBracket (k R : Type*) [CommRing k] [CommRing R] [Algebra k R] : PoissonAlgebra k R :=
  ⟨0, fun _ => rfl, fun _ _ _ => by simp, fun _ _ _ => by simp⟩

/-- `Nondegenerate` rejects a degenerate bracket: the zero bracket on `ℚ[x]` is not the bracket of
a symplectic form (its Hamiltonian map `Ω[ℚ[x]⁄ℚ] → Derivation ℚ ℚ[x] ℚ[x]` is zero, so it misses
`d/dx`). -/
theorem not_nondegenerate_zeroBracket :
    ¬ (zeroBracket ℚ (MvPolynomial (Fin 1) ℚ)).Nondegenerate := by
  intro h
  have h0 : (zeroBracket ℚ (MvPolynomial (Fin 1) ℚ)).hamiltonianDerivation = 0 := by
    exact Derivation.ext fun f => Derivation.ext fun g => rfl
  have hz : (zeroBracket ℚ (MvPolynomial (Fin 1) ℚ)).hamiltonianDerivation.liftKaehlerDifferential
      = 0 := by
    rw [h0]
    exact (KaehlerDifferential.linearMapEquivDerivation ℚ _).symm.map_zero
  obtain ⟨ω, hω⟩ := h.2 (pderiv 0)
  rw [hz] at hω
  have := congrArg (fun D : Derivation ℚ _ _ => D (X 0)) hω
  simp only [LinearMap.zero_apply, Derivation.zero_apply, pderiv_X_self] at this
  exact zero_ne_one this

/-- The point `Spec k`, over `Spec k` by the identity. -/
def pt (k : Type u) [Field k] : Scheme.{u} := Spec (.of k)

instance (k : Type u) [Field k] : (pt k).Over (Spec (.of k)) := ⟨𝟙 (Spec (.of k))⟩

instance (k : Type u) [Field k] : IsAffine (pt k) := inferInstanceAs (IsAffine (Spec (.of k)))

instance (k : Type u) [Field k] : Smooth (pt k ↘ Spec (.of k)) :=
  inferInstanceAs (Smooth (𝟙 (Spec (.of k))))

/-- `k → Γ(Spec k, 𝒪)` (through the identity `Spec k ⟶ Spec k`) is bijective. -/
lemma algebraMap_pt_bijective (k : Type u) [Field k] :
    Function.Bijective (algebraMap k Γ(pt k, ⊤)) := by
  have h : algebraMap k Γ(pt k, ⊤) = (Scheme.Hom.appLE (𝟙 (Spec (.of k))) ⊤ ⊤ le_top).hom.comp
      (Scheme.ΓSpecIso (.of k)).inv.hom := rfl
  rw [h, id_appLE_top]
  exact (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv.bijective

/-- `k → Γ(Spec k, U)` is surjective on every open `U` (`U = ∅` or `U = Spec k`). -/
lemma algebraMap_pt_surjective (k : Type u) [Field k] (U : (pt k).Opens) :
    Function.Surjective (algebraMap k Γ(pt k, U)) := by
  have : Subsingleton (pt k) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  by_cases hU : (U : Set (pt k)).Nonempty
  · obtain rfl : U = ⊤ := TopologicalSpace.Opens.ext hU.eq_univ
    exact (algebraMap_pt_bijective k).2
  · obtain rfl : U = ⊥ :=
      TopologicalSpace.Opens.ext (Set.not_nonempty_iff_eq_empty.mp hU)
    exact fun y => ⟨0, Subsingleton.elim _ _⟩

/-- On every open of the point `Spec k` the zero bracket is nondegenerate: `Ω = 0` and there are
no nonzero `k`-derivations. -/
theorem zeroBracket_nondegenerate_pt (k : Type u) [Field k] (U : (pt k).Opens) :
    (zeroBracket k Γ(pt k, U)).Nondegenerate := by
  have hs := algebraMap_pt_surjective k U
  have := KaehlerDifferential.subsingleton_of_surjective k Γ(pt k, U) hs
  have : Subsingleton (Derivation k Γ(pt k, U) Γ(pt k, U)) :=
    ⟨fun D D' => Derivation.ext fun x => by
      obtain ⟨c, rfl⟩ := hs x
      rw [Derivation.map_algebraMap, Derivation.map_algebraMap]⟩
  exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩

/-- The symplectic structure of the point: the zero bracket on every affine open. -/
def symplecticPt (k : Type u) [Field k] : (pt k).SymplecticBracket k where
  poisson U := zeroBracket k Γ(pt k, U)
  nondegenerate U := zeroBracket_nondegenerate_pt k U
  map_bracket _ _ _ := map_zero _

/-- The base is a field, so the dimensions are relative to `k`: over every field `k` of
characteristic `0` the point `Spec k` carries the classical completely integrable system
`A_cl = k`, since `2 · dim k = 0 = dim Spec k`. (Over the base `ℤ`, which the definition
excludes, the absolute dimensions would give `2 · dim ℤ = 2 ≠ 1 = dim Spec ℤ` and no
system.) -/
theorem nonempty_completelyIntegrableSystem_pt (k : Type u) [Field k] [CharZero k] :
    Nonempty ((pt k).CompletelyIntegrableSystem (symplecticPt k)) :=
  ⟨{ subalgebra := ⊥
     bracket_eq_zero := fun _ _ _ _ _ => rfl
     two_mul_dim := by
       have hA : ringKrullDim (⊥ : Subalgebra k Γ(pt k, ⊤)) = ringKrullDim k :=
         (ringKrullDim_eq_of_ringEquiv
           (Algebra.botEquivOfInjective (algebraMap_pt_bijective k).1).toRingEquiv)
       have hY : topologicalKrullDim (pt k) = ringKrullDim k :=
         PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim k
       rw [hA, hY, ringKrullDim_eq_zero_of_isField (Field.toIsField k), mul_zero] }⟩

/-- The affine plane `𝔸² = Spec ℚ[x, y]`. -/
abbrev A2 : Scheme := Spec (.of R2)

instance : A2.Over (Spec (.of ℚ)) := inferInstanceAs ((Spec (.of R2)).Over (Spec (.of ℚ)))

instance : Smooth (A2 ↘ Spec (.of ℚ)) := by
  have : Algebra.Smooth ℚ R2 := ⟨inferInstance, inferInstance⟩
  change Smooth (Spec (.of R2) ↘ Spec (.of ℚ))
  rw [specOverSpec_over, HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact RingHom.smooth_algebraMap.mpr inferInstance

/-- `D(x) ∪ D(y) = 𝔸² ∖ {0}`, an open of `PrimeSpectrum ℚ[x, y]`. -/
def puncturedSet : TopologicalSpace.Opens (PrimeSpectrum R2) :=
  PrimeSpectrum.basicOpen (X 0 : R2) ⊔ PrimeSpectrum.basicOpen (X 1 : R2)

/-- `𝔸² ∖ {0}` as an open of `𝔸²`. -/
def puncturedOpen : A2.Opens := puncturedSet

/-- The punctured plane `𝔸² ∖ {0}`, a smooth `ℚ`-scheme that is not affine (its global functions
are `ℚ[x, y]` by Hartogs, which is not proved here). -/
def punctured : Scheme := puncturedOpen.toScheme

instance : punctured.Over (Spec (.of ℚ)) := ⟨puncturedOpen.ι ≫ (A2 ↘ Spec (.of ℚ))⟩

instance : Smooth (punctured ↘ Spec (.of ℚ)) := by
  change Smooth (puncturedOpen.ι ≫ (A2 ↘ Spec (.of ℚ)))
  infer_instance

/-- The coordinates `(x, y)` of `𝔸² ∖ {0} ⊆ 𝔸²`. -/
def Fp : punctured ⟶ Spec (.of R2) := puncturedOpen.ι

instance : Etale Fp := inferInstanceAs (Etale puncturedOpen.ι)

theorem hFp : Fp ≫ Spec.map (CommRingCat.ofHom (algebraMap ℚ R2)) = punctured ↘ Spec (.of ℚ) :=
  rfl

/-- The symplectic structure `dx ∧ dy` of `𝔸² ∖ {0}`, on every affine open. -/
def symplecticPunctured : punctured.SymplecticBracket ℚ := etaleSymplectic₂ Fp hFp

/-- `ℚ[x] ⊆ Γ(𝔸² ∖ {0}, 𝒪)`. -/
def xAlgebra : Subalgebra ℚ Γ(punctured, ⊤) :=
  (rename ![(0 : Fin 2)]).range.map (coordAlg hFp ⊤)

/-- The functions of `x` Poisson-commute for `dx ∧ dy` on every affine open of `𝔸² ∖ {0}`. -/
theorem xAlgebra_bracket_eq_zero :
    ∀ f ∈ xAlgebra, ∀ g ∈ xAlgebra, ∀ U : punctured.affineOpens,
      (symplecticPunctured.poisson U).bracket
        ((punctured.presheaf.map (homOfLE (le_top : (U : punctured.Opens) ≤ ⊤)).op).hom f)
        ((punctured.presheaf.map (homOfLE (le_top : (U : punctured.Opens) ≤ ⊤)).op).hom g) =
        0 := by
  intro f hf g hg U
  obtain ⟨_, hx, rfl⟩ := Subalgebra.mem_map.mp hf
  obtain ⟨p, rfl⟩ := (AlgHom.mem_range _).mp hx
  obtain ⟨_, hy, rfl⟩ := Subalgebra.mem_map.mp hg
  obtain ⟨q, rfl⟩ := (AlgHom.mem_range _).mp hy
  have h1 := pderiv_rename_eq_zero ![(0 : Fin 2)] 1 (by decide)
  have hres : ∀ r, (punctured.presheaf.map (homOfLE (le_top : (U : punctured.Opens) ≤ ⊤)).op).hom
      (coord Fp ⊤ r) = coord Fp U r := fun r =>
    RingHom.congr_fun (res_comp_coord Fp (le_top : (U : punctured.Opens) ≤ ⊤)) r
  change (symplecticPunctured.poisson U).bracket
    ((punctured.presheaf.map (homOfLE (le_top : (U : punctured.Opens) ≤ ⊤)).op).hom
      (coord Fp ⊤ _))
    ((punctured.presheaf.map (homOfLE (le_top : (U : punctured.Opens) ≤ ⊤)).op).hom
      (coord Fp ⊤ _)) = 0
  rw [hres, hres, symplecticPunctured, etaleSymplectic₂_coord]
  simp [darbouxFun₂, h1]

/-- The generic point `(0)` of `𝔸²`. -/
def q₀ : PrimeSpectrum R2 := ⟨RingHom.ker (RingHom.id R2), RingHom.ker_isPrime _⟩

/-- The generic point `(y)` of the line `y = 0`. -/
def q₁ : PrimeSpectrum R2 :=
  ⟨RingHom.ker (aeval ![X 0, 0] : R2 →ₐ[ℚ] R2), RingHom.ker_isPrime _⟩

/-- The closed point `(x - 1, y)`. -/
def q₂ : PrimeSpectrum R2 := ⟨RingHom.ker (aeval ![1, 0] : R2 →ₐ[ℚ] ℚ), RingHom.ker_isPrime _⟩

lemma mem_puncturedOpen {q : PrimeSpectrum R2} (h : (X 0 : R2) ∉ q.asIdeal) :
    q ∈ (puncturedSet : Set (PrimeSpectrum R2)) :=
  Or.inl h

lemma X_zero_sub_one_ne_zero : (X 0 - 1 : R2) ≠ 0 := fun h => by
  simpa using congrArg (MvPolynomial.eval (fun _ => (0 : ℚ))) h

lemma q₀_lt_q₁ : q₀.asIdeal < q₁.asIdeal := by
  refine SetLike.lt_iff_le_and_exists.mpr ⟨fun p hp => ?_, X 1, ?_, ?_⟩
  · have hp : p = 0 := hp
    simp [q₁, RingHom.mem_ker, hp]
  · simp [q₁, RingHom.mem_ker]
  · simp [q₀, RingHom.mem_ker, X_ne_zero]

lemma q₁_lt_q₂ : q₁.asIdeal < q₂.asIdeal := by
  have hcomp : ∀ p : R2, aeval ![(1 : ℚ), 0] (aeval ![X 0, (0 : R2)] p) = aeval ![(1 : ℚ), 0] p :=
    fun p => by
      rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
      have e : (fun i => aeval ![(1 : ℚ), 0] (![X 0, (0 : R2)] i)) = ![(1 : ℚ), 0] := by
        funext i
        fin_cases i <;> simp
      rw [e]
  refine SetLike.lt_iff_le_and_exists.mpr ⟨fun p hp => ?_, X 0 - 1, ?_, ?_⟩
  · have hp : aeval ![X 0, (0 : R2)] p = 0 := hp
    change aeval ![(1 : ℚ), 0] p = 0
    rw [← hcomp, hp, map_zero]
  · simp [q₂, RingHom.mem_ker]
  · simpa [q₁, RingHom.mem_ker] using X_zero_sub_one_ne_zero

/-- `dim (𝔸² ∖ {0}) = 2`: at most `dim 𝔸² = 2`, and the chain `(x - 1, y) ⊃ (y) ⊃ (0)` of points
of `𝔸² ∖ {0}` gives a chain of length `2` of irreducible closed subsets. -/
theorem topologicalKrullDim_punctured : topologicalKrullDim punctured = 2 := by
  change topologicalKrullDim (puncturedSet : Set (PrimeSpectrum R2)) = 2
  apply le_antisymm
  · calc _ ≤ topologicalKrullDim (PrimeSpectrum R2) := topologicalKrullDim_subspace_le _ _
      _ = ringKrullDim R2 := PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim R2
      _ = 2 := by
        rw [MvPolynomial.ringKrullDim_of_isNoetherianRing,
          ringKrullDim_eq_zero_of_isField (Field.toIsField ℚ)]
        simp only [Nat.card_eq_fintype_card, Fintype.card_fin, zero_add]
        rfl
  · let P := (puncturedSet : Set (PrimeSpectrum R2))
    let Z : P → TopologicalSpace.IrreducibleCloseds P := fun x =>
      ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩
    have hs : ∀ x y : P, x ⤳ y ↔ x.1.asIdeal ≤ y.1.asIdeal := fun x y => by
      rw [subtype_specializes_iff, ← PrimeSpectrum.le_iff_specializes,
        PrimeSpectrum.asIdeal_le_asIdeal]
    have hlt : ∀ a b : P, a.1.asIdeal < b.1.asIdeal → Z b < Z a := fun a b hab =>
      lt_of_le_not_ge (specializes_iff_closure_subset.mp ((hs a b).mpr hab.le))
        fun h => hab.not_ge ((hs b a).mp (specializes_iff_closure_subset.mpr h))
    have h₀ : q₀ ∈ P := mem_puncturedOpen (by simp [q₀, RingHom.mem_ker, X_ne_zero])
    have h₁ : q₁ ∈ P := mem_puncturedOpen (by simp [q₁, RingHom.mem_ker, X_ne_zero])
    have h₂ : q₂ ∈ P := mem_puncturedOpen (by simp [q₂, RingHom.mem_ker])
    let c : LTSeries (TopologicalSpace.IrreducibleCloseds P) :=
      ⟨2, ![Z ⟨q₂, h₂⟩, Z ⟨q₁, h₁⟩, Z ⟨q₀, h₀⟩], fun i => by
        fin_cases i
        · exact hlt ⟨q₁, h₁⟩ ⟨q₂, h₂⟩ q₁_lt_q₂
        · exact hlt ⟨q₀, h₀⟩ ⟨q₁, h₁⟩ q₀_lt_q₁⟩
    exact_mod_cast Order.LTSeries.length_le_krullDim c

/-- `2 · dim ℚ[x] = 2 = dim (𝔸² ∖ {0})`. -/
theorem two_mul_ringKrullDim_xAlgebra :
    2 * ringKrullDim xAlgebra = topologicalKrullDim punctured := by
  have hne : Nonempty ↥(puncturedOpen.ι ''ᵁ ⊤) := by
    rw [Scheme.Opens.ι_image_top]
    exact ⟨⟨q₀, mem_puncturedOpen (by simp [q₀, RingHom.mem_ker, X_ne_zero])⟩⟩
  have hint : IsIntegral A2 := inferInstanceAs (IsIntegral (Spec (.of R2)))
  have hinj : Function.Injective (coordAlg hFp ⊤) := by
    change Function.Injective ((A2.presheaf.map
      (homOfLE (le_top : puncturedOpen.ι ''ᵁ ⊤ ≤ ⊤)).op).hom.comp
      (Scheme.ΓSpecIso (.of R2)).inv.hom)
    rw [RingHom.coe_comp]
    exact Function.Injective.comp (map_injective_of_isIntegral (X := A2) (H := hne)
      (homOfLE (le_top : puncturedOpen.ι ''ᵁ ⊤ ≤ ⊤)))
      (Scheme.ΓSpecIso (.of R2)).symm.commRingCatIsoToRingEquiv.injective
  have hA : ringKrullDim xAlgebra = ringKrullDim (MvPolynomial (Fin 1) ℚ) :=
    (ringKrullDim_eq_of_ringEquiv ((AlgEquiv.ofInjective _
      (rename_injective _ (by decide))).trans (Subalgebra.equivMapOfInjective _
        (coordAlg hFp ⊤) hinj)).toRingEquiv).symm
  rw [hA, topologicalKrullDim_punctured, MvPolynomial.ringKrullDim_of_isNoetherianRing,
    ringKrullDim_eq_zero_of_isField (Field.toIsField ℚ)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin, zero_add]
  rfl

/-- The classical completely integrable system `ℚ[x] ⊆ Γ(𝔸² ∖ {0}, 𝒪)` for `dx ∧ dy`, on a
scheme that is not affine (the restriction of the Lagrangian fibration `(x, y) ↦ x`). -/
def puncturedSystem : punctured.CompletelyIntegrableSystem symplecticPunctured where
  subalgebra := xAlgebra
  bracket_eq_zero := xAlgebra_bracket_eq_zero
  two_mul_dim := two_mul_ringKrullDim_xAlgebra

/-- Off affine schemes: on `𝔸² ∖ {0}` with `dx ∧ dy`, `ℚ[x]` is a classical completely integrable
system (it Poisson-commutes on every affine open and `2 · dim ℚ[x] = 2 = dim (𝔸² ∖ {0})`). The
structure is built here, so both fields are checked by this proposition. -/
theorem exists_completelyIntegrableSystem_punctured :
    ∃ S : punctured.CompletelyIntegrableSystem symplecticPunctured, S.subalgebra = xAlgebra :=
  ⟨{ subalgebra := xAlgebra
     bracket_eq_zero := xAlgebra_bracket_eq_zero
     two_mul_dim := two_mul_ringKrullDim_xAlgebra }, rfl⟩

end Integrable

section Quantum

open MonoidalLeftAction

variable {C D : Type*} [Category C] [MonoidalCategory C] [Category D] [MonoidalLeftAction C D]
  (Δ : C ⥤ D) [Δ.LeftLinear C]

/-- `O_q` generates the point insertion: `Δ_x(V) ≅ V ⊙ O_q` for every `V`. -/
theorem obj_iso_actionObj_quantumStructureSheaf (V : C) :
    Nonempty (Δ.obj V ≅ V ⊙ₗ Δ.quantumStructureSheaf) :=
  ⟨Δ.mapIso (ρ_ V).symm ≪≫ (Functor.LeftLinear.μₗIso Δ V (𝟙_ C)).symm⟩

/-- For `q = 1`, when `Δ_x` is monoidal, `O_q` is the unit `O` of `QC(Loc_{G^∨}(S))`. -/
theorem quantumStructureSheaf_iso_unit [MonoidalCategory D] [Δ.Monoidal] :
    Nonempty (Δ.quantumStructureSheaf ≅ 𝟙_ D) :=
  ⟨(Functor.Monoidal.εIso Δ).symm⟩

section Disc

variable (C : Type*) [Category C] [MonoidalCategory C]

/-- The identity functor of `C`, left linear for the action of `C` on itself
(`μₗ = δₗ = 𝟙`): the point insertion `Δ_x = id` for `S` a disc. -/
instance idLeftLinear : (𝟭 C).LeftLinear C where
  μₗ _ _ := 𝟙 _
  δₗ _ _ := 𝟙 _
  μₗ_comp_δₗ _ _ := Category.comp_id _
  δₗ_comp_μₗ _ _ := Category.comp_id _

/-- Degenerate case (characterisation 3): for `S` a disc, `QC_q = Rep_q(G^∨)` acting on itself and
`Δ_x = id`, so `O_q` is the trivial representation `𝟙`. -/
theorem quantumStructureSheaf_id_iso_unit :
    Nonempty ((𝟭 C).quantumStructureSheaf ≅ 𝟙_ C) :=
  ⟨Iso.refl _⟩

end Disc

end Quantum

end RelativeSanity
