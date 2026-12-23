import Canon.AlgebraicGeometry.AffineGrassmannian.FunctorOfPoints
import Canon.AlgebraicGeometry.AffineGrassmannian.FunctorOfPoints.Sanity

noncomputable section

universe u

open CategoryTheory Limits
open TensorProduct AlgebraicGeometry LaurentSeries

namespace RT.Witnesses.AlgebraicGeometry.AffineGrassmannian.FunctorOfPoints

section Rep

variable {R : Type*} {A : Type*} [CommRing R] [CommRing A]
  [Bialgebra R A]

/-- Group-like elements placed along the diagonal are the matrix coefficients of a
representation. -/
def diagonalGroupLike {m : ℕ} (χ : Fin m → A)
    (hχ : ∀ l, IsGroupLikeElem R (χ l)) : Bialgebra.MatrixCoefficients R A m where
  coeff := Matrix.diagonal χ
  comul_coeff a b := by
    rcases eq_or_ne a b with hab | hab
    · subst hab
      rw [Finset.sum_eq_single a (fun c _ hc => by simp [hc.symm]) (by simp)]
      simp [(hχ a).comul_eq_tmul_self]
    · rw [Matrix.diagonal_apply_ne _ hab, map_zero]
      refine Eq.symm (Finset.sum_eq_zero fun c _ => ?_)
      rcases eq_or_ne a c with hac | hac
      · subst hac
        simp [hab]
      · simp [hac]
  counit_coeff a b := by
    rcases eq_or_ne a b with hab | hab
    · subst hab
      simp [(hχ a).counit_eq_one]
    · simp [hab]

end Rep

/-- The two-dimensional representation of `𝔾_m = Spec ℚ[t^±]` over `ℚ` whose weights are `1` and
`-1`. Its coefficient matrix is `diag(t, t⁻¹)`: this is the standard representation of `SL_2`
restricted to the maximal torus. -/
def weightRep :
    Bialgebra.MatrixCoefficients ℚ (LaurentPolynomial ℚ) 2 :=
  diagonalGroupLike ![LaurentPolynomial.T 1, LaurentPolynomial.T (-1)] fun l => by
    fin_cases l <;> exact AddMonoidAlgebra.isGroupLikeElem_single_one _

/-- The coordinate ring `𝔽₂[ℤ × ℤ/2] = 𝔽₂[t^±][y]/(y² - 1)` of the group `𝔾_m × μ₂`
over `𝔽₂`. -/
abbrev ringGmMu2 : Type :=
  AddMonoidAlgebra (ZMod 2) (ℤ × ZMod 2)

instance : CharP ringGmMu2 2 :=
  charP_of_injective_algebraMap (fun (a b : ZMod 2) hab => by
    obtain hs | hs := AddMonoidAlgebra.single_inj.1 hab
    · exact hs.2
    · exact hs.1.trans hs.2.symm) 2

/-- The map `𝔽₂[ℤ] → 𝔽₂[ℤ × ℤ/2]` of coordinate rings, dual to projecting `𝔾_m × μ₂`
onto `𝔾_m`. -/
abbrev gmInclusion :
    AddMonoidAlgebra (ZMod 2) ℤ →ₐc[ZMod 2] ringGmMu2 :=
  AddMonoidAlgebra.mapDomainBialgHom (ZMod 2) <|
    AddMonoidHom.inl ℤ (ZMod 2)

/-- Setting `y = 1`, that is `h ↦ h(t, 1)`, retracts the ring onto `𝔽₂[t^±]`. -/
abbrev gmRetraction :
    ringGmMu2 →ₐc[ZMod 2] AddMonoidAlgebra (ZMod 2) ℤ :=
  AddMonoidAlgebra.mapDomainBialgHom (ZMod 2) <|
    AddMonoidHom.fst ℤ (ZMod 2)

/-- The one-dimensional representations of `𝔾_m × μ₂` obtained by pulling back the
characters `t^w` of `𝔾_m`. -/
def gmCharacters (w : ℤ) :
    Bialgebra.MatrixCoefficients (ZMod 2) ringGmMu2 1 :=
  diagonalGroupLike ![AddMonoidAlgebra.single (w, 0) 1] fun l => by
    fin_cases l
    exact AddMonoidAlgebra.isGroupLikeElem_single_one _

lemma gmInclusion_single (w : ℤ) (s : ZMod 2) :
    gmInclusion (AddMonoidAlgebra.single w s) = AddMonoidAlgebra.single (w, 0) s :=
  AddMonoidAlgebra.mapDomainBialgHom_single _ _ _

lemma gmRetraction_gmInclusion (f : AddMonoidAlgebra (ZMod 2) ℤ) :
    gmRetraction (gmInclusion f) = f := by
  induction f
    using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | single w s =>
    rw [gmInclusion_single, AddMonoidAlgebra.mapDomainBialgHom_single]
    rfl

lemma antipode_gmInclusion (f : AddMonoidAlgebra (ZMod 2) ℤ) :
    HopfAlgebra.antipode (ZMod 2) (gmInclusion f)
      = gmInclusion (HopfAlgebra.antipode (ZMod 2) f) := by
  induction f
    using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | single w s =>
    rw [gmInclusion_single, AddMonoidAlgebra.antipode_single,
      AddMonoidAlgebra.antipode_single, gmInclusion_single]
    simp

lemma sq_eq_retraction_sq (f : ringGmMu2) :
    gmInclusion (gmRetraction f) ^ 2 = f ^ 2 := by
  rw [← map_pow, ← map_pow]
  induction f
    using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => rw [CharTwo.add_sq, map_add, map_add, h₁, h₂]
  | single w s =>
    rw [sq, AddMonoidAlgebra.single_mul_single,
      AddMonoidAlgebra.mapDomainBialgHom_single, gmInclusion_single]
    congr 1
    ext
    · rfl
    · show (0 : ZMod 2) = w.2 + w.2
      rw [CharTwo.add_self_eq_zero]

/-- An approximation of the non-reduced group `G~κ = 𝔾_m × μ₂` over `𝔽₂` by its reduction
`G~*κ = 𝔾_m = Spec 𝔽₂[t^±]`, for the family of characters `t^a` of `𝔾_m`. Here
`H* = 𝔽₂[t^±] ⊊ H`, and an element `h ∈ H` agrees with `h(t, 1)` up to the nilpotent ideal
`(y - 1)`. -/
def gmMu2Approximation :
    HopfAlgebra.FiniteTypeApproximation (ZMod 2) ringGmMu2 gmCharacters where
  carrier := AlgHom.range
    (gmInclusion : AddMonoidAlgebra (ZMod 2) ℤ →ₐ[ZMod 2] ringGmMu2)
  comul_mem := by
    rintro _ ⟨b, rfl⟩
    show Coalgebra.comul (R := ZMod 2) (gmInclusion b) ∈ _
    rewrite [← CoalgHomClass.map_comp_comul_apply]
    induction Coalgebra.comul (R := ZMod 2) b using TensorProduct.induction_on with
    | zero =>
      rw [map_zero]
      exact zero_mem _
    | tmul b₁ b₂ =>
      rw [TensorProduct.map_tmul]
      exact Submodule.subset_span ⟨_, ⟨b₁, rfl⟩, _, ⟨b₂, rfl⟩, rfl⟩
    | add z₁ z₂ h₁ h₂ =>
      rw [map_add]
      exact add_mem h₁ h₂
  antipode_mem := by
    rintro _ ⟨b, rfl⟩
    exact ⟨HopfAlgebra.antipode (ZMod 2) b, (antipode_gmInclusion b).symm⟩
  fg := by
    rw [← Algebra.map_top]
    refine Subalgebra.FG.map _ ?_
    exact Algebra.FiniteType.out
  coeff_mem w l l' := ⟨AddMonoidAlgebra.single w 1, by
    fin_cases l
    fin_cases l'
    exact gmInclusion_single w 1⟩
  exists_nilpotent_sub b := ⟨gmInclusion (gmRetraction b), ⟨_, rfl⟩, 2, by
    rw [CharTwo.sub_eq_add, CharTwo.add_sq,
      sq_eq_retraction_sq, CharTwo.add_self_eq_zero]⟩

/-- The subalgebra `H*` of `gmMu2Approximation` is not all of `H`, since it misses the element
`y = (0, 1)`. -/
theorem gmMu2Approximation_ne_top :
    gmMu2Approximation.carrier ≠ ⊤ := by
  intro hall
  have hy : AddMonoidAlgebra.single ((0 : ℤ), (1 : ZMod 2)) (1 : ZMod 2) ∈
      gmMu2Approximation.carrier := hall ▸ Algebra.mem_top
  obtain ⟨b, hb⟩ := hy
  change gmInclusion b = _ at hb
  have hback := congrArg gmRetraction hb
  rw [gmRetraction_gmInclusion, AddMonoidAlgebra.mapDomainBialgHom_single] at hback
  subst hback
  rw [gmInclusion_single] at hb
  obtain hs | hs := AddMonoidAlgebra.single_inj.1 hb
  · exact absurd (congrArg Prod.snd hs.1) (by decide)
  · exact one_ne_zero hs.1

section Lattice

variable (F : Type*) [Field F]
variable {d : ℕ}

/-- For a coweight `w ∈ ℤᵈ`, the lattice `t^w Λ₀ = ⊕ᵣ t^{wᵣ} F[[t]]` inside
`F((t))^d`. -/
def coweightLattice (w : Fin d → ℤ) :
    Submodule F (Fin d → LaurentSeries F) where
  carrier := {f | ∀ r, ∀ e < w r, (f r).coeff e = 0}
  add_mem' hf hg r e he := by
    simp only [Pi.add_apply, HahnSeries.coeff_add, hf r e he, hg r e he, add_zero]
  zero_mem' r e _ := by
    simp only [Pi.zero_apply, HahnSeries.coeff_zero]
  smul_mem' c f hf r e he := by
    simp only [Pi.smul_apply, HahnSeries.coeff_smul, hf r e he, smul_zero]

/-- `t^w Λ₀` as an `F`-point of `Gr_{GL_d}`, where all entries of the coweight satisfy
`|wᵣ| ≤ B`. -/
def coweightPoint (w : Fin d → ℤ) (B : ℕ)
    (hw : ∀ r, -(B : ℤ) ≤ w r ∧ w r ≤ B) :
    LatticeGrassmannian F d where
  carrier := coweightLattice F w
  t_mem f hf r e he := by
    show (HahnSeries.single (1 : ℤ) (1 : F) * f r).coeff e = 0
    have shift := HahnSeries.coeff_single_mul_add (r := (1 : F)) (x := f r) (a := e - 1) (b := 1)
    rw [sub_add_cancel] at shift
    have hprev : (f r).coeff (e - 1) = 0 := hf r (e - 1) (by omega)
    rw [shift, hprev, mul_zero]
  exists_band := ⟨B, And.intro
    (fun f hf r e he => hf r e (by have hr := (hw r).2; omega))
    (fun f hf r e he => hf r e (by have hr := (hw r).1; omega)), inferInstance⟩

end Lattice

/-- The lattice `t^{(1,-1)} Λ₀ = t ℚ[[t]] ⊕ t⁻¹ ℚ[[t]]`, a point of `Gr_{GL_2}(ℚ)`. It is the
torus-fixed point attached to the coweight `(1, -1)`; it lies in `Gr^{(1)}` and differs from the
base point. -/
def coweightPointTwo :
    LatticeGrassmannian ℚ 2 :=
  coweightPoint ℚ ![1, -1] 1 fun l => by fin_cases l <;> simp

section Trivial

open scoped MonObj
open MonoidalCategory
open CartesianMonoidalCategory

variable {D : Type*} [Category D] [CartesianMonoidalCategory D]
variable (H V : D) [GrpObj H]

/-- The action of `H` on `H ⊗ V` that multiplies the `H`-coordinate on the left. -/
abbrev leftModObj : ModObj H (H ⊗ V) where
  smul := (α_ H H V).inv ≫ μ ▷ V
  one_smul := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [leftUnitor_hom, MonObj.one_eq_one,
      MonObj.comp_one, MonObj.mul_eq_mul, MonObj.comp_mul]
  mul_smul := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [mul_assoc, MonObj.mul_eq_mul,
      MonObj.comp_mul]

attribute [local instance]
  leftModObj

/-- The formula defining the left action. -/
lemma left_smul :
    ModObj.smul (M := H) (X := H ⊗ V) = (α_ H H V).inv ≫ μ ▷ V :=
  rfl

/-- Acting on the left does not change the `V`-coordinate. -/
lemma left_smul_snd :
    ModObj.smul (M := H) (X := H ⊗ V) ≫ snd H V = snd H (H ⊗ V) ≫ snd H V := by
  rw [left_smul]
  simp

/-- The shear map, sending `(g, h, y)` to `((g h, y), (h, y))`, is invertible. The inverse
recovers `g` as the quotient of the two `H`-coordinates. -/
lemma isIso_left_shear [HasPullbacks D] : IsIso
    (pullback.lift (ModObj.smul (M := H) (X := H ⊗ V)) (snd H (H ⊗ V)) (left_smul_snd H V)) := by
  refine ⟨lift
    ((pullback.fst (snd H V) (snd H V) ≫ fst H V) *
      (pullback.snd (snd H V) (snd H V) ≫ fst H V)⁻¹)
    (pullback.snd _ _), ?_, ?_⟩
  · apply CartesianMonoidalCategory.hom_ext <;> simp only [Category.assoc, lift_fst, lift_snd,
      MonObj.comp_mul, GrpObj.comp_inv, pullback.lift_fst_assoc, pullback.lift_snd_assoc,
      pullback.lift_snd, Category.id_comp]
    simp [MonObj.mul_eq_mul, MonObj.comp_mul, left_smul]
  · apply pullback.hom_ext <;> simp only [Category.assoc, pullback.lift_fst,
      pullback.lift_snd, lift_snd, Category.id_comp]
    apply CartesianMonoidalCategory.hom_ext; swap
    · simp [pullback.condition, left_smul]
    · simp [MonObj.mul_eq_mul, MonObj.comp_mul, left_smul]

/-- The section `y ↦ (1, y)` of the projection `H ⊗ V → V`. -/
def unitSection : V ⟶ H ⊗ V :=
  lift (toUnit V ≫ η[H]) (𝟙 V)

@[reassoc (attr := simp)]
lemma unitSection_snd :
    unitSection H V ≫ snd H V = 𝟙 V :=
  lift_snd _ _

variable {B : Scheme.{u}} (𝒦 E : Over B)
variable [GrpObj 𝒦]

/-- The projection `𝒦 ×_B E → E` is surjective, because the unit section splits it. -/
lemma surjective_snd :
    Surjective (snd 𝒦 E).left := by
  have hid : Surjective ((unitSection 𝒦 E).left ≫ (snd 𝒦 E).left) := by
    rw [← Over.comp_left, unitSection_snd, Over.id_left]
    infer_instance
  exact Surjective.of_comp (unitSection 𝒦 E).left _

/-- If `𝒦` is flat and locally of finite presentation, then `𝒦 ×_B E → E` is a
`𝒦`-torsor, the trivial one. -/
def trivialTorsor [Flat 𝒦.hom]
    [LocallyOfFinitePresentation 𝒦.hom] :
    Scheme.Torsor 𝒦 E where
  tot := 𝒦 ⊗ E
  proj := snd 𝒦 E
  smul_proj := left_smul_snd 𝒦 E
  isIso_act := isIso_left_shear 𝒦 E
  flat := by
    rw [Over.snd_left]
    infer_instance
  surjective := surjective_snd 𝒦 E
  locallyOfFinitePresentation := by
    rw [Over.snd_left]
    infer_instance

end Trivial

section Family

variable {Y B : Scheme.{u}} (q : Y ⟶ B)
variable (𝒦 : Over Y) [GrpObj 𝒦] [Flat 𝒦.hom] [LocallyOfFinitePresentation 𝒦.hom]
variable (E : Y.IdealSheafData) (U : Over B)
  (s : {s : U.left ⟶ Y // s ≫ q = U.hom})

/-- The `U`-point of `Bun` given by the trivial `𝒦`-bundle over `Y ×_B U`. -/
abbrev trivialBun : Bun q 𝒦 :=
  ⟨U, trivialTorsor 𝒦 ((Over.pullback q).obj U)⟩

/-- The trivial bundle, trivialised along `E + k s` by restricting the unit section. -/
def trivialDivisorTrivialization (k : ℕ) :
    Bun.DivisorTrivialization q 𝒦 E k where
  toBun := trivialBun q 𝒦 U
  x := s
  triv :=
    (Bun.divisorIdeal q E s k).subschemeι ≫ (unitSection 𝒦 ((Over.pullback q).obj U)).left
  triv_proj := by
    show _ ≫ _ ≫ (CartesianMonoidalCategory.snd 𝒦 _).left = _
    rw [← Over.comp_left, unitSection_snd,
      Over.id_left, Category.comp_id]

/-- The trivial bundle together with the unit trivialisations along every `E + k s`, which
are compatible as `k` varies. -/
def trivialFormalTrivialization :
    Bun.FormalTrivialization q 𝒦 E where
  toBun := trivialBun q 𝒦 U
  x := s
  triv k := (trivialDivisorTrivialization q 𝒦 E U s k).triv
  triv_proj k := (trivialDivisorTrivialization q 𝒦 E U s k).triv_proj
  triv_compat _ :=
    Scheme.IdealSheafData.inclusion_subschemeι_assoc _ _

end Family

/-- The field `ℚ`, bundled as an object of `CommRingCat`. -/
abbrev ringQ : CommRingCat.{0} := .of ℚ

/-- The polynomial ring `ℚ[x]`, whose spectrum is the affine line. -/
abbrev ringA1 : CommRingCat.{0} := .of (Polynomial ℚ)

/-- The structure morphism `𝔸¹_ℚ → Spec ℚ` of the affine line, our curve. -/
abbrev affineLine :
    Spec ringA1 ⟶ Spec ringQ :=
  Spec.map <| CommRingCat.ofHom <| algebraMap ℚ (Polynomial ℚ)

/-- `Spec ℚ` over itself, used as the test scheme `T`. -/
abbrev baseT : Over (Spec ringQ) :=
  Over.mk (𝟙 (Spec ringQ))

/-- The section `Spec ℚ → 𝔸¹_ℚ` picking out the point `x = 0`. -/
def origin :
    {s : baseT.left ⟶ Spec ringA1 // s ≫ affineLine = baseT.hom} :=
  ⟨Spec.map (CommRingCat.ofHom
      (Polynomial.evalRingHom (0 : ℚ))), by
    rw [← Spec.map_comp]
    refine .trans ?_ (Spec.map_id ringQ)
    congr 1
    ext c
    simp⟩

/-- The divisor `Δ = V(x - 1)` in `𝔸¹_ℚ`, i.e. the point `1`. -/
def pointOne : Scheme.IdealSheafData (Spec ringA1) :=
  Scheme.IdealSheafData.ofIdealTop <|
    Ideal.span {(Scheme.ΓSpecIso ringA1).inv.hom (Polynomial.X - 1)}

/-- The Laurent polynomials `ℚ[t, t⁻¹]`, the coordinate ring of `𝔾_m`. -/
abbrev ringGm : CommRingCat.{0} := .of (LaurentPolynomial ℚ)

/-- The multiplicative group `𝔾_m` as a scheme over `Spec ℚ`. -/
abbrev gmQ : Over (Spec ringQ) :=
  (Spec ringGm).asOver (Spec ringQ)

instance : GrpObj (Over.mk gmQ.hom) :=
  inferInstanceAs (GrpObj gmQ)

instance : Flat gmQ.hom := by
  change Flat (Spec.map <| CommRingCat.ofHom <| algebraMap ℚ (LaurentPolynomial ℚ))
  rw [Flat.SpecMap_iff]
  exact RingHom.flat_algebraMap_iff.2 inferInstance

instance :
    LocallyOfFinitePresentation gmQ.hom := by
  have hpres : Algebra.FinitePresentation ℚ (LaurentPolynomial ℚ) :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  change LocallyOfFinitePresentation
    (Spec.map <| CommRingCat.ofHom <| algebraMap ℚ (LaurentPolynomial ℚ))
  rewrite [LocallyOfFinitePresentation.SpecMap_iff]
  exact RingHom.finitePresentation_algebraMap.mpr hpres

/-- `𝔾_m` base changed to the affine line, the constant group scheme
`𝔾_m × 𝔸¹ → 𝔸¹`. -/
abbrev gmA1 : Over (Spec ringA1) :=
  Over.mk (pullback.snd gmQ.hom affineLine)

instance : GrpObj gmA1 :=
  Over.grpObjMkPullbackSnd

instance : Flat gmA1.hom := by
  dsimp
  infer_instance

instance : LocallyOfFinitePresentation gmA1.hom := by
  dsimp
  infer_instance

/-- For the curve `X = 𝔸¹_ℚ` with `S = T = Spec ℚ` and `n = 2`, the `T`-point `(O², id)` of
`Gr^+_X(∞)`; it has degree `0`, so it lies in `Quot^0`. -/
def basedEmbeddingA1 :
    BasedEmbedding affineLine 2 baseT :=
  FunctorOfPointsSanity.trivialBasedEmbedding
    affineLine 2 baseT

/-- For `X = 𝔸¹_ℚ`, `S = T = Spec ℚ` and `n = 2`, a `T`-point of `Gr^+_X(1)`: the origin `x = 0`
together with `(O², id)`, which is in particular an isomorphism away from the graph of `x`. -/
def pointedBasedEmbeddingA1 :
    PointedBasedEmbedding affineLine 2 1 baseT where
  toBasedEmbedding :=
    FunctorOfPointsSanity.trivialBasedEmbedding
      affineLine 2 baseT
  points := {origin}
  card_points := Finset.card_singleton origin
  disjoint y hy z hz hyz := by
    rw [Finset.mem_singleton] at hy hz
    exact (hyz (hy.trans hz.symm)).elim
  isIso_off W _ := Iso.isIso_hom ((Scheme.Modules.pullback W.ι).mapIso (Iso.refl _))

/-- For `X = 𝔸¹_ℚ`, `S = T = Spec ℚ`, `G = 𝔾_m` and `Δ = {1}`, a `T`-point of `M_{Δ,2}`: the
origin `x = 0` and the trivial `𝔾_m`-bundle, trivialised on `Δ + 2x` by its unit section. -/
def divisorTrivializationA1 :
    Bun.DivisorTrivialization affineLine gmA1 pointOne 2 :=
  trivialDivisorTrivialization affineLine gmA1
    pointOne baseT origin 2

/-- For `X = 𝔸¹_ℚ`, `S = T = Spec ℚ`, `G = 𝔾_m` and `Δ = {1}`, a `T`-point of `M_Δ`: the origin
`x = 0` and the trivial `𝔾_m`-bundle, with the unit section as compatible trivialisation on every
`Δ + n x`. -/
def formalTrivializationA1 :
    Bun.FormalTrivialization affineLine gmA1 pointOne :=
  trivialFormalTrivialization affineLine gmA1
    pointOne baseT origin

section XPlusTwo

open Polynomial

/-- The base change `X_T = 𝔸¹_ℚ ×_{Spec ℚ} Spec ℚ` of the affine line. -/
abbrev affineLineT : Scheme.{0} :=
  ((Over.pullback affineLine).obj baseT).left

instance : IsAffine affineLineT := by
  dsimp [affineLineT]
  infer_instance

/-- The ring map regarding a polynomial in `x` as a global function on `X_T`. -/
def toAffineLineT :
    ℚ[X] →+* Γ(affineLineT, ⊤) :=
  (pullback.snd baseT.hom affineLine).appTop.hom.comp
    (Scheme.ΓSpecIso ringA1).inv.hom

/-- The function `x - 1` lies in the ideal of `Δ_T`. -/
lemma toAffineLineT_X_sub_one_mem : toAffineLineT (X - 1) ∈
    (pullback.snd pointOne.subschemeι
      (pullback.snd baseT.hom affineLine)).ker.ideal ⟨⊤,
        (isAffineOpen_top affineLineT :)⟩ := by
  -- first on `𝔸¹` itself: `x - 1` restricts to zero on `Δ`
  have vanish :
      (Scheme.ΓSpecIso ringA1).inv.hom (X - 1) ∈ RingHom.ker
        (pointOne.subschemeι.app ⊤).hom := by
    have kerEq := pointOne.ker_subschemeι_app ⟨⊤, isAffineOpen_top _⟩
    erw [kerEq]
    simp only [Scheme.IdealSheafData.ofIdealTop_ideal, pointOne]
    rw [Ideal.map_span]
    apply Ideal.subset_span
    refine ⟨_, ⟨Set.mem_singleton _, ?_⟩⟩
    have idLe : (homOfLE le_top : (⊤ : (Spec ringA1).Opens) ⟶ ⊤) = 𝟙 _ := rfl
    rw [idLe, op_id, CategoryTheory.Functor.map_id]
    rfl
  rw [RingHom.mem_ker] at vanish
  -- then transport along the cartesian square defining `Δ_T`
  rewrite [Scheme.Hom.ker_apply, RingHom.mem_ker]
  change ((pullback.snd baseT.hom affineLine).appTop ≫ (pullback.snd
    pointOne.subschemeι (pullback.snd baseT.hom affineLine)).appTop).hom _ = 0
  rewrite [← Scheme.Hom.comp_appTop, ← pullback.condition]
  rw [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply]
  erw [vanish]
  exact map_zero _

/-- The function `x` lies in the ideal of the graph of the origin. -/
lemma toAffineLineT_X_mem :
    toAffineLineT X ∈
      (BasedEmbedding.graph affineLine origin).ker.ideal ⟨⊤,
        (isAffineOpen_top affineLineT :)⟩ := by
  have hsub : Subsingleton baseT.left := inferInstanceAs (Subsingleton (PrimeSpectrum ℚ))
  have hqc : QuasiCompact (BasedEmbedding.graph affineLine origin) := by
    refine ⟨fun _ _ _ => ?_⟩
    exact Set.Subsingleton.isCompact Set.subsingleton_of_subsingleton
  rewrite [Scheme.Hom.ker_apply, RingHom.mem_ker]
  change ((pullback.snd baseT.hom affineLine).appTop ≫ (BasedEmbedding.graph
    affineLine origin).appTop).hom _ = 0
  rewrite [← Scheme.Hom.comp_appTop, BasedEmbedding.graph]
  rw [pullback.lift_snd, origin]
  have natural := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (evalRingHom (0 : ℚ)))
  rw [← CommRingCat.comp_apply, ← natural, CommRingCat.comp_apply]
  simp

variable (k : ℕ)

/-- Since `x + 2` is coprime to `(x - 1) x^k`, it becomes invertible on
`Δ + k x = V((x - 1) x^k)`. -/
lemma isUnit_xPlusTwo : IsUnit <|
    (Bun.divisorIdeal affineLine pointOne origin k).subschemeι.appTop
      (toAffineLineT (X + 2)) := by
  -- the equation `(x - 1) x^k` of the divisor restricts to zero on it
  have eqnMem : toAffineLineT ((X - 1) * X ^ k) ∈
      (Bun.divisorIdeal affineLine pointOne origin k).ideal ⟨⊤,
        (isAffineOpen_top affineLineT :)⟩ := by
    simp only [Bun.divisorIdeal, id, Pi.mul_apply, Pi.pow_apply,
      Scheme.IdealSheafData.ideal_mul, Scheme.IdealSheafData.ideal_pow]
    rw [map_mul, map_pow]
    refine Ideal.mul_mem_mul toAffineLineT_X_sub_one_mem ?_
    exact Ideal.pow_mem_pow toAffineLineT_X_mem k
  have kerEq := (Bun.divisorIdeal affineLine pointOne origin k).ker_subschemeι_app ⟨⊤,
    (isAffineOpen_top affineLineT :)⟩
  have eqnZero : (Bun.divisorIdeal affineLine pointOne origin k).subschemeι.appTop
      (toAffineLineT ((X - 1) * X ^ k)) = 0 := by
    rw [← kerEq] at eqnMem
    exact eqnMem
  -- explicit Bézout relations with each of the two factors
  have copOne : IsCoprime (X + 2 : ℚ[X]) (X - 1) := by
    have third : C (1 / 3 : ℚ) * C (3 : ℚ) = 1 := by
      rw [← C_mul]; norm_num
    have three : (C (3 : ℚ) : ℚ[X]) = 3 := by rw [map_ofNat]
    rw [three] at third
    refine ⟨C (1 / 3 : ℚ), -C (1 / 3 : ℚ), ?_⟩
    linear_combination third
  have copOrigin : IsCoprime (X + 2 : ℚ[X]) X := by
    have half : C (1 / 2 : ℚ) * C (2 : ℚ) = 1 := by
      rw [← C_mul]; norm_num
    have two : (C (2 : ℚ) : ℚ[X]) = 2 := by rw [map_ofNat]
    rw [two] at half
    refine ⟨C (1 / 2 : ℚ), -C (1 / 2 : ℚ), ?_⟩
    linear_combination half
  have copEqn : IsCoprime (X + 2 : ℚ[X]) ((X - 1) * X ^ k) :=
    IsCoprime.mul_right copOne (IsCoprime.pow_right copOrigin)
  obtain ⟨a, b, hab⟩ := copEqn
  have bezout : toAffineLineT a * toAffineLineT (X + 2) +
      toAffineLineT b * toAffineLineT ((X - 1) * X ^ k) = 1 := by
    rw [← map_mul, ← map_mul, ← map_add, hab, map_one]
  have restricted :=
    congrArg (Bun.divisorIdeal affineLine pointOne origin k).subschemeι.appTop.hom bezout
  rw [map_add, map_mul, map_mul, eqnZero, mul_zero, add_zero, map_one] at restricted
  refine IsUnit.of_mul_eq_one_right
    ((Bun.divisorIdeal affineLine pointOne origin k).subschemeι.appTop (toAffineLineT a)) ?_
  exact restricted

/-- The closed subscheme of `X_T` cut out by the divisor `Δ + k x`. -/
abbrev divisorSubscheme : Scheme.{0} :=
  (Bun.divisorIdeal affineLine pointOne origin k).subscheme

/-- The ring map `ℚ[t^±] → Γ(Δ + k x)` taking `t` to the unit `x + 2`. -/
def xPlusTwoHom :
    ringGm ⟶ Γ(divisorSubscheme k, ⊤) :=
  CommRingCat.ofHom <| AddMonoidAlgebra.liftNCRingHom
    (((Bun.divisorIdeal affineLine pointOne origin k).subschemeι ≫
      pullback.fst baseT.hom affineLine).appTop.hom.comp
        (Scheme.ΓSpecIso ringQ).inv.hom)
    ((Units.coeHom _).comp (zpowersHom _ (isUnit_xPlusTwo k).unit))
    (fun _ _ => Commute.all _ _)

/-- The unit `x + 2`, seen as a morphism `Δ + k x → 𝔾_m`. -/
def xPlusTwoToGm :
    divisorSubscheme k ⟶ Spec ringGm :=
  (divisorSubscheme k).toSpecΓ ≫ Spec.map (xPlusTwoHom k)

/-- A scheme has at most one morphism to `Spec ℚ`. -/
lemma to_specQ_ext {Z : Scheme.{0}} (a b : Z ⟶ Spec ringQ) :
    a = b := by
  apply ext_of_isAffine
  refine (cancel_epi (Scheme.ΓSpecIso ringQ).inv).1 ?_
  ext1
  apply RingHom.ext_rat

/-- The morphism `Δ + k x → 𝔾_m × 𝔸¹` of schemes over `𝔸¹` with first component
`x + 2`. -/
def xPlusTwoToGmA1 :
    divisorSubscheme k ⟶ gmA1.left :=
  pullback.lift (xPlusTwoToGm k)
    ((Bun.divisorIdeal affineLine pointOne origin k).subschemeι ≫
      pullback.snd baseT.hom affineLine)
    (to_specQ_ext _ _)

/-- `x + 2` as a section over `Δ + k x` of the trivial `𝔾_m`-bundle. -/
def xPlusTwoSection : divisorSubscheme k ⟶
    (trivialBun affineLine gmA1 baseT).torsor.tot.left :=
  pullback.lift (xPlusTwoToGmA1 k)
    (Bun.divisorIdeal affineLine pointOne origin k).subschemeι
    (pullback.lift_snd _ _ _)

/-- For `X = 𝔸¹_ℚ`, `S = T = Spec ℚ`, `G = 𝔾_m` and `Δ = {1}`, a `T`-point of `M_{Δ,k}` whose
trivialisation is not the unit: the origin `x = 0` and the trivial `𝔾_m`-bundle, trivialised on
`Δ + k x` by `x + 2`. The trivial bundle has automorphism group `ℚ^×`, and `x + 2` is already
non-constant on `Δ + 2x`; so for `k ≥ 2` this point is not isomorphic to the unit one. -/
def divisorTrivializationXPlusTwo :
    Bun.DivisorTrivialization affineLine gmA1 pointOne k where
  toBun :=
    trivialBun affineLine gmA1 baseT
  x := origin
  triv := xPlusTwoSection k
  triv_proj :=
    pullback.lift_snd _ _ _

/-- The trivialisation in `divisorTrivializationXPlusTwo` really is `x + 2`: projecting it to
`𝔾_m` yields the morphism attached to the unit `x + 2` of `Γ(Δ + k x)`. -/
theorem divisorTrivializationXPlusTwo_triv_gm :
    (divisorTrivializationXPlusTwo k).triv ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
      xPlusTwoToGm k := by
  dsimp only [xPlusTwoToGmA1, xPlusTwoSection, divisorTrivializationXPlusTwo]
  erw [pullback.lift_fst_assoc]
  erw [pullback.lift_fst]

/-- Projecting `xPlusTwoToGmA1` to `𝔾_m` gives `xPlusTwoToGm`. -/
lemma xPlusTwoToGmA1_fst : xPlusTwoToGmA1 k ≫
    pullback.fst gmQ.hom affineLine = xPlusTwoToGm k :=
  pullback.lift_fst _ _ _

/-- Projecting `xPlusTwoToGmA1` to `𝔸¹` gives the structure map of `Δ + k x`. -/
lemma xPlusTwoToGmA1_snd : xPlusTwoToGmA1 k ≫ pullback.snd gmQ.hom affineLine =
    (Bun.divisorIdeal affineLine pointOne origin k).subschemeι ≫ pullback.snd
      baseT.hom affineLine :=
  pullback.lift_snd _ _ _

/-- Projecting `xPlusTwoSection` to the group scheme `𝒢` gives `xPlusTwoToGmA1`. -/
lemma xPlusTwoSection_fst :
    xPlusTwoSection k ≫
        pullback.fst gmA1.hom ((Over.pullback affineLine).obj baseT).hom =
      xPlusTwoToGmA1 k :=
  pullback.lift_fst _ _ _

/-- Projecting `xPlusTwoSection` to `X_T` gives the closed immersion of `Δ + k x`. -/
lemma xPlusTwoSection_snd :
    xPlusTwoSection k ≫
        pullback.snd gmA1.hom ((Over.pullback affineLine).obj baseT).hom =
      (Bun.divisorIdeal affineLine pointOne origin k).subschemeι :=
  pullback.lift_snd _ _ _

/-- The value of `xPlusTwoHom` on the monomial `t^e` is `(x + 2)^e`. -/
lemma xPlusTwoHom_single (e : ℤ) :
    (xPlusTwoHom k).hom (AddMonoidAlgebra.single e 1) =
      (((isUnit_xPlusTwo k).unit ^ e : Γ(divisorSubscheme k, ⊤)ˣ) :
        Γ(divisorSubscheme k, ⊤)) := by
  refine (AddMonoidAlgebra.liftNCRingHom_single _ _
    (fun _ _ => Commute.all _ _) e 1).trans ?_
  simp only [map_one, one_mul]
  rfl

/-- The unit `x + 2` of `Δ + (k+1) x` restricts to the unit `x + 2` of `Δ + k x`. -/
lemma inclusion_appTop_xPlusTwoHom
    (hle : Bun.divisorIdeal affineLine pointOne origin (k + 1) ≤
      Bun.divisorIdeal affineLine pointOne origin k) :
    xPlusTwoHom (k + 1) ≫ (Scheme.IdealSheafData.inclusion hle).appTop =
      xPlusTwoHom k := by
  -- restriction from `X_T` factors through the larger divisor
  have restr : ∀ g, (Scheme.IdealSheafData.inclusion hle).appTop.hom
      ((Bun.divisorIdeal affineLine pointOne origin (k + 1)).subschemeι.appTop.hom g) =
      (Bun.divisorIdeal affineLine pointOne origin k).subschemeι.appTop.hom g := by
    intro g
    rewrite [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop]
    rw [Scheme.IdealSheafData.inclusion_subschemeι]
  have unitRestr : Units.map ((Scheme.IdealSheafData.inclusion hle).appTop.hom :
        Γ((Bun.divisorIdeal affineLine pointOne origin (k + 1)).subscheme, ⊤) →*
          Γ((Bun.divisorIdeal affineLine pointOne origin k).subscheme, ⊤))
      (isUnit_xPlusTwo (k + 1)).unit = (isUnit_xPlusTwo k).unit :=
    Units.ext (restr _)
  ext1
  -- it is enough to compare on the monomials `t^z`
  refine AddMonoidAlgebra.ringHom_ext' (RingHom.ext_rat _ _) (MonoidHom.ext fun z => ?_)
  change (Scheme.IdealSheafData.inclusion hle).appTop.hom
    ((xPlusTwoHom (k + 1)).hom (AddMonoidAlgebra.single (Multiplicative.toAdd z) 1)) =
      (xPlusTwoHom k).hom (AddMonoidAlgebra.single (Multiplicative.toAdd z) 1)
  rw [xPlusTwoHom_single, xPlusTwoHom_single, ← unitRestr, ← map_zpow]
  rfl

/-- The section `x + 2` over `Δ + (k+1) x` restricts to the one over `Δ + k x`. -/
lemma inclusion_xPlusTwoSection
    (hle : Bun.divisorIdeal affineLine pointOne origin (k + 1) ≤
      Bun.divisorIdeal affineLine pointOne origin k) :
    Scheme.IdealSheafData.inclusion hle ≫ xPlusTwoSection (k + 1) =
      xPlusTwoSection k := by
  have toGm : Scheme.IdealSheafData.inclusion hle ≫ xPlusTwoToGm (k + 1) = xPlusTwoToGm k := by
    rw [xPlusTwoToGm, xPlusTwoToGm,
      ← Category.assoc, Scheme.toSpecΓ_naturality, Category.assoc,
      ← Spec.map_comp, inclusion_appTop_xPlusTwoHom]
  have toGroup :
      Scheme.IdealSheafData.inclusion hle ≫ xPlusTwoToGmA1 (k + 1) = xPlusTwoToGmA1 k := by
    apply pullback.hom_ext
    · rewrite [Category.assoc, xPlusTwoToGmA1_fst, xPlusTwoToGmA1_fst]
      exact toGm
    · rw [Category.assoc, xPlusTwoToGmA1_snd,
        xPlusTwoToGmA1_snd, Scheme.IdealSheafData.inclusion_subschemeι_assoc]
  refine pullback.hom_ext
    ((Category.assoc _ _ _).trans ?_) ((Category.assoc _ _ _).trans ?_)
  · refine (congrArg _ (xPlusTwoSection_fst _)).trans ?_
    exact toGroup.trans (xPlusTwoSection_fst k).symm
  · refine (congrArg _ (xPlusTwoSection_snd _)).trans ?_
    exact (Scheme.IdealSheafData.inclusion_subschemeι hle).trans (xPlusTwoSection_snd k).symm

/-- For `X = 𝔸¹_ℚ`, `S = T = Spec ℚ`, `G = 𝔾_m` and `Δ = {1}`, a `T`-point of `M_Δ` with
non-constant formal trivialisation at `x`: the origin `x = 0` and the trivial `𝔾_m`-bundle,
trivialised compatibly on every `Δ + n x` by `x + 2`. As `Aut = ℚ^×`, it does not agree with the
unit trivialisation up to automorphism. -/
def formalTrivializationXPlusTwo :
    Bun.FormalTrivialization affineLine gmA1 pointOne where
  toBun :=
    trivialBun affineLine gmA1 baseT
  x := origin
  triv j := xPlusTwoSection j
  triv_proj _ :=
    pullback.lift_snd _ _ _
  triv_compat j := inclusion_xPlusTwoSection j _

/-- At each level `k`, the trivialisation in `formalTrivializationXPlusTwo` has `𝔾_m`-coordinate
`x + 2`. -/
theorem formalTrivializationXPlusTwo_triv_gm :
    formalTrivializationXPlusTwo.triv k ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
      xPlusTwoToGm k :=
  divisorTrivializationXPlusTwo_triv_gm k

end XPlusTwo

section XEmbedding

/-- A global function `g` restricted to `W`, viewed in the ring of scalars `𝒪_X(W)`. -/
def resTop {X : Scheme.{u}} (g : Γ(X, ⊤))
    (W : X.Opensᵒᵖ) : X.ringCatSheaf.obj.obj W :=
  X.presheaf.map (homOfLE le_top).op g

/-- Restriction is transitive, i.e. `g|_V` restricts to `g|_W` on `W`. -/
lemma resTop_map {X : Scheme.{u}} (g : Γ(X, ⊤))
    {V W : X.Opensᵒᵖ} (j : V ⟶ W) :
    X.presheaf.map j (resTop g V : Γ(X, V.unop)) =
      (resTop g W : Γ(X, W.unop)) := by
  simp only [resTop]
  rewrite [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

/-- A global function `c` acts on any `𝒪_X`-module by scaling; this is the resulting
endomorphism. -/
def smulEnd {X : Scheme.{u}}
    (N : X.Modules) (c : Γ(X, ⊤)) :
    N ⟶ N where
  val :=
    { app W := ModuleCat.ofHom
        { toFun s := resTop c W • s
          map_add' _ _ := smul_add _ _ _
          map_smul' a s := by
            dsimp
            rw [smul_smul, smul_smul]
            congr 1
            exact mul_comm (G := Γ(X, W.unop)) (resTop c W) a }
      naturality {W W'} j := by
        ext s
        dsimp
        erw [N.val.map_smul]
        congr 1
        exact (resTop_map c j).symm }

/-- Scaling `𝒪_X` by a global function `c ≠ 0` is a monomorphism when `X` is
integral. -/
lemma mono_smulEnd_unit {X : Scheme.{u}}
    [IsIntegral X] (c : Γ(X, ⊤)) (c_ne : c ≠ 0) :
    Mono (smulEnd
      (SheafOfModules.unit X.ringCatSheaf) c) := by
  refine Functor.mono_of_mono_map
    (Scheme.Modules.toPresheafOfModules X) ?_
  refine PresheafOfModules.mono_of_injective (fun W a b hab => ?_)
  replace hab : @id Γ(X, W.unop) (resTop c W) * @id Γ(X, W.unop) a =
      @id Γ(X, W.unop) (resTop c W) * @id Γ(X, W.unop) b := hab
  rcases isEmpty_or_nonempty W.unop with hW | hW
  · -- over the empty open there is only one section
    have hbot : W.unop = ⊥ := by
      exact TopologicalSpace.Opens.ext
        (Set.eq_empty_iff_forall_notMem.2 fun x hx => hW.false ⟨x, hx⟩)
    have : Subsingleton Γ(X, W.unop) := by rw [hbot]; infer_instance
    exact Subsingleton.elim (α := Γ(X, W.unop)) _ _
  · -- over a nonempty open `c` stays nonzero, so it can be cancelled
    have hne : @id Γ(X, W.unop) (resTop c W) ≠ 0 := fun hzero =>
      c_ne (map_injective_of_isIntegral X (homOfLE le_top : W.unop ⟶ ⊤)
        (hzero.trans (map_zero _).symm))
    exact (mul_left_cancel₀ (M₀ := Γ(X, W.unop)) hne hab :)

/-- Monomorphisms of modules stay monomorphisms after pullback along an isomorphism of
schemes, since that pullback is an equivalence of categories. -/
lemma mono_pullback_map_of_isIso {X Y : Scheme.{u}}
    (f : X ⟶ Y) [IsIso f] {P Q : Y.Modules} (m : P ⟶ Q) [Mono m] :
    Mono ((Scheme.Modules.pullback f).map m) := by
  let pullEquiv : Y.Modules ≌ X.Modules :=
    CategoryTheory.Equivalence.mk (Scheme.Modules.pullback f) (Scheme.Modules.pullback (inv f))
      ((Scheme.Modules.pullbackId Y).symm.trans
        ((Scheme.Modules.pullbackCongr (IsIso.inv_hom_id f).symm).trans
          (Scheme.Modules.pullbackComp (inv f) f).symm))
      ((Scheme.Modules.pullbackComp f (inv f)).trans
        ((Scheme.Modules.pullbackCongr (IsIso.hom_inv_id f)).trans
          (Scheme.Modules.pullbackId X)))
  have : (Scheme.Modules.pullback f).IsEquivalence := pullEquiv.isEquivalence_functor
  infer_instance

/-- `Spec κ(p) → Spec ℚ` is an isomorphism for the point `p` of `Spec ℚ`, being a closed
immersion that is surjective onto a reduced scheme; so the residue field is `ℚ`. -/
lemma isIso_fromSpecResidueField_baseT (p : baseT.left) :
    IsIso (baseT.left.fromSpecResidueField p) := by
  have hsub : Subsingleton baseT.left := inferInstanceAs (Subsingleton (PrimeSpectrum ℚ))
  have hred : IsReduced baseT.left := inferInstanceAs (IsReduced (Spec ringQ))
  have huniv : ({p} : Set baseT.left) = Set.univ :=
    Set.eq_univ_of_forall fun z => Subsingleton.elim z p
  have hclosed : IsClosedImmersion (baseT.left.fromSpecResidueField p) := by
    refine isClosed_singleton_iff_isClosedImmersion.1 ?_
    rw [huniv]
    exact isClosed_univ
  have hsurj : Surjective (baseT.left.fromSpecResidueField p) :=
    ⟨fun z => ⟨Classical.arbitrary (Spec (baseT.left.residueField p)), Subsingleton.elim _ _⟩⟩
  exact isIso_of_isClosedImmersion_of_surjective (baseT.left.fromSpecResidueField p)

/-- The inclusion of the fibre `X_p → X_T` is an isomorphism when `T = Spec ℚ`. -/
lemma isIso_fibre (p : baseT.left) :
    IsIso ((Over.pullback affineLine).map
      (Over.homMk (U := Over.mk (baseT.left.fromSpecResidueField p ≫ baseT.hom))
        (baseT.left.fromSpecResidueField p) rfl)).left := by
  have hforget : IsIso ((Over.forget (Spec ringQ)).map (Over.homMk
      (U := Over.mk (baseT.left.fromSpecResidueField p ≫ baseT.hom))
      (V := baseT) (baseT.left.fromSpecResidueField p) rfl)) :=
    isIso_fromSpecResidueField_baseT p
  have hover : IsIso (Over.homMk
      (U := Over.mk (baseT.left.fromSpecResidueField p ≫ baseT.hom))
      (V := baseT) (baseT.left.fromSpecResidueField p) rfl) :=
    isIso_of_reflects_iso _ (Over.forget (Spec ringQ))
  exact Functor.map_isIso (Over.forget (Spec ringA1))
    ((Over.pullback affineLine).map _)

/-- The structure map of `T = Spec ℚ` over `Spec ℚ` is an identity, hence invertible. -/
instance :
    IsIso baseT.hom :=
  inferInstanceAs (IsIso (𝟙 _))

/-- Integrality of `X_T`, transported from `𝔸¹_ℚ`. -/
instance :
    IsIntegral affineLineT :=
  IsIntegral.of_isIso
    (inv (pullback.snd baseT.hom affineLine))

/-- The map `ℚ[x] → Γ(X_T)`, in fact an isomorphism, is injective. -/
lemma toAffineLineT_injective :
    Function.Injective toAffineLineT := by
  have hsnd : IsIso (pullback.snd baseT.hom affineLine) := inferInstance
  have htop : IsIso (pullback.snd baseT.hom affineLine).appTop :=
    inferInstanceAs
      (IsIso ((pullback.snd baseT.hom affineLine).app ⊤))
  have inj₁ :=
    (ConcreteCategory.bijective_of_isIso (pullback.snd baseT.hom affineLine).appTop).1
  have inj₂ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso ringA1).inv).1
  exact inj₁.comp inj₂

/-- On `X_T`, the free module on one generator is the structure sheaf. -/
def freeOneIso :
    (SheafOfModules.free (R := affineLineT.ringCatSheaf) (ULift.{0} (Fin 1)) :
      affineLineT.Modules) ≅ SheafOfModules.unit _ :=
  coproductUniqueIso _

/-- Scaling by the coordinate `x` of `X_T`, written as an endomorphism of the free module
on `Fin 1`. -/
def xEmbedding :
    (SheafOfModules.free (R := affineLineT.ringCatSheaf) (ULift.{0} (Fin 1)) :
      affineLineT.Modules) ⟶
        SheafOfModules.free (ULift.{0} (Fin 1)) :=
  freeOneIso.hom ≫
    smulEnd _ (toAffineLineT Polynomial.X) ≫
      freeOneIso.inv

/-- Since `X_T` is integral and `x ≠ 0` on it, scaling by `x` is a monomorphism. -/
lemma mono_xEmbedding :
    Mono xEmbedding := by
  have hscale := mono_smulEnd_unit (X := affineLineT) (toAffineLineT Polynomial.X)
    (fun hzero =>
      Polynomial.X_ne_zero (toAffineLineT_injective (hzero.trans (map_zero _).symm)))
  unfold xEmbedding
  exact @mono_comp _ _ _ _ _ _ inferInstance _
    (@mono_comp _ _ _ _ _ _ hscale _ (@IsIso.mono_of_iso _ _ _ _ _
      (Iso.isIso_hom freeOneIso.symm)))

/-- A degree `1` point of `Gr^+_X(∞)(T)`, where `X = 𝔸¹_ℚ`, `S = T = Spec ℚ` and `n = 1`: the
pair `(O, x ·)`. This is the inclusion `O(-0) ⊂ O` viewed as a map `O → O`, with cokernel `O/x`,
i.e. the point of `Quot^1` supported at the origin. On the fibre `X_s ≅ 𝔸¹_ℚ` the map `x ·` is
injective without being an isomorphism. -/
def basedEmbeddingX :
    BasedEmbedding affineLine 1 baseT where
  L :=
    SheafOfModules.free (ULift.{0} (Fin 1))
  isLocallyFreeOfRank := FunctorOfPointsSanity.trivialBasedEmbedding affineLine 1 baseT
    |>.isLocallyFreeOfRank
  t := xEmbedding
  mono_fibre p := by
    have hfib := isIso_fibre p
    exact @mono_pullback_map_of_isIso _ _ _ _ _ _
      xEmbedding mono_xEmbedding

/-- A point of `X_T` outside the graph of `x = 0` lies in `D(x)`, because `(x)` is the
only prime of `ℚ[x]` that contains `x`. -/
lemma mem_basicOpen_xT {z : affineLineT}
    (off : ∀ p, BasedEmbedding.graph affineLine origin p ≠ z) :
    z ∈ affineLineT.basicOpen
      (toAffineLineT Polynomial.X) := by
  by_contra hnot
  -- the image of `z` in `𝔸¹` is a prime containing `x`
  have himg : (pullback.snd baseT.hom affineLine).base z ∉ (Spec ringA1).basicOpen
      ((Scheme.ΓSpecIso ringA1).inv Polynomial.X) := by
    rw [← Scheme.Hom.mem_preimage,
      Scheme.preimage_basicOpen_top]
    exact hnot
  rw [basicOpen_eq_of_affine] at himg
  have hX : Polynomial.X ∈
      ((pullback.snd baseT.hom affineLine).base z : PrimeSpectrum (Polynomial ℚ)).asIdeal := by
    by_contra hX
    exact himg ((PrimeSpectrum.mem_basicOpen _ _).2 hX)
  have hmax :
      (Ideal.span {Polynomial.X} : Ideal (Polynomial ℚ)).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible
      Polynomial.irreducible_X
  -- points of `X_T` are determined by their image in `𝔸¹`
  have hinj : Function.Injective (pullback.snd baseT.hom affineLine).base := by
    intro a b hab
    have hback := congrArg (inv (pullback.snd baseT.hom affineLine)).base hab
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, IsIso.hom_inv_id] at hback
    exact hback
  obtain ⟨p⟩ : Nonempty baseT.left :=
    inferInstanceAs (Nonempty (Spec ringQ))
  refine off p (hinj ?_)
  rw [← Scheme.Hom.comp_apply,
    BasedEmbedding.graph, pullback.lift_snd]
  refine PrimeSpectrum.ext ?_
  change Ideal.comap (Polynomial.evalRingHom (0 : ℚ)) (p : PrimeSpectrum ℚ).asIdeal = _
  have hprime : (p : PrimeSpectrum ℚ).asIdeal.IsPrime := PrimeSpectrum.isPrime _
  rw [Ideal.eq_bot_of_prime (p : PrimeSpectrum ℚ).asIdeal,
    ← RingHom.ker_eq_comap_bot, Polynomial.ker_evalRingHom,
    map_zero, sub_zero]
  exact hmax.eq_of_le
    (PrimeSpectrum.isPrime _).ne_top ((Ideal.span_singleton_le_iff_mem _).2 hX)

/-- On any open contained in `D(x)`, the restriction of `x` is invertible. -/
lemma isUnit_resTop_xT {V : affineLineT.Opens}
    (hV : V ≤ affineLineT.basicOpen (toAffineLineT Polynomial.X)) :
    IsUnit (@id Γ(affineLineT, V)
      (resTop (toAffineLineT Polynomial.X) (.op V))) := by
  have hres := (affineLineT.toRingedSpace.isUnit_res_basicOpen
    (toAffineLineT Polynomial.X)).map (affineLineT.presheaf.map (homOfLE hV).op).hom
  have hcomp : IsUnit ((affineLineT.presheaf.map (homOfLE (affineLineT.basicOpen_le _)).op ≫
      affineLineT.presheaf.map (homOfLE hV).op).hom (toAffineLineT Polynomial.X)) := hres
  rw [← Functor.map_comp] at hcomp
  exact hcomp

/-- Over an open contained in `D(x)`, scaling `𝒪` by `x` becomes an isomorphism. -/
lemma isIso_restrict_smulEnd (V : affineLineT.Opens)
    (hV : V ≤ affineLineT.basicOpen (toAffineLineT Polynomial.X)) :
    IsIso ((Scheme.Modules.restrictFunctor V.ι).map (smulEnd
      (SheafOfModules.unit _) (toAffineLineT Polynomial.X))) := by
  refine Scheme.Modules.Hom.isIso_iff_isIso_app.2 fun W => ?_
  have hW : V.ι ''ᵁ W ≤ affineLineT.basicOpen (toAffineLineT Polynomial.X) :=
    (V.ι.image_le_opensRange W).trans (by simpa using hV)
  have hunit := isUnit_resTop_xT hW
  refine (ConcreteCategory.isIso_iff_bijective _).2 ?_
  exact hunit.unit.mulLeft_bijective

/-- A point of `Gr^+_X(1)(T)`, where `X = 𝔸¹_ℚ`, `S = T = Spec ℚ` and `n = 1`: the origin `x = 0`
together with `(O, x ·)`. It is the modification `O(-0) ⊂ O` of degree `1` at the origin, which is
an isomorphism precisely away from the graph of `x = 0`. -/
def pointedBasedEmbeddingX :
    PointedBasedEmbedding affineLine 1 1 baseT where
  toBasedEmbedding :=
    basedEmbeddingX
  points := {origin}
  card_points :=
    Finset.card_singleton _
  disjoint p hp q hq hpq := by
    rw [Finset.mem_singleton] at hp hq
    exact (hpq (hp.trans hq.symm)).elim
  isIso_off V hV := by
    have hle : V ≤ affineLineT.basicOpen (toAffineLineT Polynomial.X) := fun z hz =>
      mem_basicOpen_xT fun p hp => hV origin (Finset.mem_singleton_self _) p (hp ▸ hz)
    have hmid := isIso_restrict_smulEnd V hle
    have hrestr : IsIso ((Scheme.Modules.restrictFunctor V.ι).map xEmbedding) := by
      have split₁ := (Scheme.Modules.restrictFunctor V.ι).map_comp freeOneIso.hom
        (smulEnd (SheafOfModules.unit _)
          (toAffineLineT Polynomial.X) ≫ freeOneIso.inv)
      have split₂ := (Scheme.Modules.restrictFunctor V.ι).map_comp
        (smulEnd (SheafOfModules.unit _)
          (toAffineLineT Polynomial.X)) freeOneIso.inv
      have hcomp : IsIso ((Scheme.Modules.restrictFunctor V.ι).map freeOneIso.hom ≫
          (Scheme.Modules.restrictFunctor V.ι).map (smulEnd
            (SheafOfModules.unit _) (toAffineLineT Polynomial.X)) ≫
          (Scheme.Modules.restrictFunctor V.ι).map freeOneIso.inv) :=
        @IsIso.comp_isIso _ _ _ _ _ _ _
          (Iso.isIso_hom ((Scheme.Modules.restrictFunctor V.ι).mapIso freeOneIso))
          (@IsIso.comp_isIso _ _ _ _ _ _ _ hmid
            (Iso.isIso_hom ((Scheme.Modules.restrictFunctor V.ι).mapIso freeOneIso.symm)))
      rw [← split₂, ← split₁] at hcomp
      exact hcomp
    exact (NatIso.isIso_map_iff
      (Scheme.Modules.restrictFunctorIsoPullback V.ι) xEmbedding).1 hrestr

end XEmbedding

section ModelSanity

/-- A global function whose scaling map on `𝒪_X` is invertible is itself a unit. -/
lemma isUnit_of_isIso_smulEnd {X : Scheme.{u}}
    (c : Γ(X, ⊤))
    (hc : IsIso (smulEnd (SheafOfModules.unit X.ringCatSheaf) c)) :
    IsUnit c := by
  have hres : resTop c (.op ⊤) = c := by
    simp only [resTop]
    have hid : (homOfLE le_top : (⊤ : X.Opens) ⟶ ⊤) = 𝟙 _ := rfl
    rw [hid, op_id, CategoryTheory.Functor.map_id]
    rfl
  have htop := (Scheme.Modules.Hom.isIso_iff_isIso_app.1 hc) ⊤
  -- a preimage of `1` is an inverse of `c`
  obtain ⟨s, hs⟩ := ((ConcreteCategory.isIso_iff_bijective _).1 htop).2 (1 : Γ(X, ⊤))
  refine IsUnit.of_mul_eq_one (a := c) s ?_
  rw [← hres]
  exact hs

/-- An open `V` over which scaling `𝒪` by `c` is invertible is contained in `D(c)`. -/
lemma le_basicOpen_of_isIso_restrict_smulEnd {X : Scheme.{u}}
    (V : X.Opens) (c : Γ(X, ⊤))
    (hc : IsIso ((Scheme.Modules.restrictFunctor V.ι).map
      (smulEnd (SheafOfModules.unit X.ringCatSheaf) c))) :
    V ≤ X.basicOpen c := by
  have htop := (Scheme.Modules.Hom.isIso_iff_isIso_app.1 hc) ⊤
  obtain ⟨s, hs⟩ :=
    ((ConcreteCategory.isIso_iff_bijective _).1 htop).2 (1 : Γ(X, V.ι ''ᵁ ⊤))
  have hunit : IsUnit (@id Γ(X, V.ι ''ᵁ ⊤) (resTop c (.op (V.ι ''ᵁ ⊤)))) :=
    IsUnit.of_mul_eq_one _ hs
  have hopen := X.basicOpen_of_isUnit hunit
  simp only [id, resTop, Scheme.basicOpen_res] at hopen
  rw [Scheme.Opens.ι_image_top] at hopen
  exact le_trans (le_of_eq hopen.symm) inf_le_right

/-- Any functor that makes `xEmbedding` invertible also makes `x · : 𝒪 → 𝒪` invertible,
as the two maps are conjugate under `freeOneIso`. -/
lemma isIso_map_smulEnd_of_isIso_map_xEmbedding {E : Type*}
    [Category E] (Φ : affineLineT.Modules ⥤ E)
    (hΦ : IsIso (Φ.map xEmbedding)) :
    IsIso (Φ.map (smulEnd
      (SheafOfModules.unit _) (toAffineLineT Polynomial.X))) := by
  have hleft : IsIso (Φ.map freeOneIso.hom) := Iso.isIso_hom (Φ.mapIso freeOneIso)
  have hright : IsIso (Φ.map freeOneIso.inv) := Iso.isIso_hom (Φ.mapIso freeOneIso.symm)
  have split₁ := Φ.map_comp freeOneIso.hom
    (smulEnd (SheafOfModules.unit _)
      (toAffineLineT Polynomial.X) ≫ freeOneIso.inv)
  have split₂ := Φ.map_comp (smulEnd (SheafOfModules.unit _) (toAffineLineT Polynomial.X))
    freeOneIso.inv
  have hcomp : IsIso (Φ.map freeOneIso.hom ≫ Φ.map (smulEnd (SheafOfModules.unit _)
      (toAffineLineT Polynomial.X)) ≫ Φ.map freeOneIso.inv) := by
    rw [← split₂, ← split₁]
    exact hΦ
  -- cancel the isomorphism on the left, then the one on the right
  have htail := @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ hleft hcomp
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hright htail

/-- The ring map `ℚ[x] → Γ(X_T)` is a bijection. -/
lemma toAffineLineT_bijective :
    Function.Bijective toAffineLineT := by
  have hproj : IsIso (pullback.snd baseT.hom affineLine).appTop :=
    inferInstanceAs (IsIso
      ((pullback.snd baseT.hom affineLine).app ⊤))
  have houter := ConcreteCategory.bijective_of_isIso (pullback.snd baseT.hom affineLine).appTop
  have hinner := ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso ringA1).inv
  exact houter.comp hinner

/-- The coordinate `x` is not invertible in `Γ(X_T, ⊤) ≅ ℚ[x]`. -/
lemma not_isUnit_toAffineLineT_X : ¬ IsUnit (toAffineLineT Polynomial.X) := by
  intro hunit
  have hX : IsUnit (Polynomial.X : Polynomial ℚ) :=
    (isUnit_map_iff (RingEquiv.ofBijective _ toAffineLineT_bijective) _).1 hunit
  exact Polynomial.not_isUnit_X hX

/-- Test (degree `1`) for `X = 𝔸¹_ℚ`, `S = T = Spec ℚ`, `n = 1`: the pair `(O, x ·)` defines a
point of `Gr^+_X(∞)(T)`, namely `basedEmbeddingX`, whose map `x ·` is not an isomorphism. Hence
its degree is not `0`; the quotient `O/xO = ℚ[x]/(x)` is a nonzero torsion sheaf supported at the
origin (a point of `Quot^1`). Concretely, `x ·` misses `1` in `Γ(X_T, ⊤) ≅ ℚ[x]`. This would
fail if based maps had to be isomorphisms, or if surjectivity on fibres were required in place of
injectivity.
Catalogue: rt-def-scheme-gr-x-based-maps-rank-n-bundles. -/
theorem exists_basedEmbedding_xEmbedding : ∃ e : BasedEmbedding affineLine 1 baseT,
    HEq e.t xEmbedding ∧ ¬ IsIso e.t := by
  refine ⟨basedEmbeddingX, HEq.rfl, fun hiso => ?_⟩
  have hsmul := isIso_map_smulEnd_of_isIso_map_xEmbedding (𝟭 affineLineT.Modules) hiso
  exact not_isUnit_toAffineLineT_X (isUnit_of_isIso_smulEnd _ hsmul)

/-- The rational point `x = c` of `𝔸¹_ℚ`, as a section `Spec ℚ → 𝔸¹_ℚ`. -/
def pointSection (q : ℚ) :
    {σ : baseT.left ⟶ Spec ringA1 //
      σ ≫ affineLine = baseT.hom} :=
  ⟨Spec.map (CommRingCat.ofHom
      (Polynomial.evalRingHom q)), by
    rw [← Spec.map_comp]
    refine Eq.trans ?_
      (Spec.map_id ringQ)
    congr 1
    ext r
    simp⟩

/-- `origin` is the section `x = 0`. -/
lemma origin_eq_pointSection :
    origin = pointSection 0 :=
  rfl

/-- The section `x = 1`. -/
abbrev pointOneSection :
    {σ : baseT.left ⟶ Spec ringA1 //
      σ ≫ affineLine = baseT.hom} :=
  pointSection 1

/-- Pulling a polynomial `f` back along the graph of `x = c` gives the constant `f(c)`. -/
lemma graph_appTop_toAffineLineT
    (q : ℚ) (g : Polynomial ℚ) :
    (BasedEmbedding.graph affineLine
        (pointSection q)).appTop (toAffineLineT g) =
      (Scheme.ΓSpecIso ringQ).inv.hom
        (g.eval q) := by
  have hnat := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (Polynomial.evalRingHom q))
  change
    ((pullback.snd baseT.hom affineLine).appTop ≫ (BasedEmbedding.graph
      affineLine (pointSection q)).appTop).hom _ = _
  rw [← Scheme.Hom.comp_appTop,
    BasedEmbedding.graph, pullback.lift_snd,
    pointSection]
  rw [← CommRingCat.comp_apply, ← hnat, CommRingCat.comp_apply]
  rfl

/-- The graph of `x = c` lands in `D(f)` if and only if `f(c)` is nonzero. -/
lemma graph_mem_basicOpen_iff
    (q : ℚ) (g : Polynomial ℚ) (p : baseT.left) :
    BasedEmbedding.graph affineLine (pointSection q) p ∈ affineLineT.basicOpen
      (toAffineLineT g) ↔ g.eval q ≠ 0 := by
  rw [← Scheme.Hom.mem_preimage,
    Scheme.preimage_basicOpen_top]
  erw [graph_appTop_toAffineLineT]
  rcases eq_or_ne (g.eval q) 0 with hz | hnz
  · rw [hz, map_zero,
      Scheme.basicOpen_zero]
    simp
  · rw [Scheme.basicOpen_of_isUnit _
      ((IsUnit.mk0 _ hnz).map _)]
    simp [hnz]

/-- Characterisation (`k = 1`) in the same setting, with `n = 1` and `t = x ·`: equipped with the
point `x = 0`, the pair `(O, x ·)` lies in `Gr^+_X(1)(T)` (see `pointedBasedEmbeddingX`); equipped
with the point `x = 1` it does not. Indeed `D(x - 1)` avoids the graph of `1` but contains `0`, so
`x` is not a unit there and `x ·` is not invertible on it. This would fail if `isIso_off` were
omitted or imposed on the wrong opens, or if the points had no relation to the locus where `t` is
not invertible.
Catalogue: rt-def-scheme-gr-x-k-pointed-based-maps. -/
theorem pointedBasedEmbedding_xEmbedding_origin_not_one : (∃ e : PointedBasedEmbedding
        affineLine 1 1 baseT, HEq e.t xEmbedding ∧ e.points = {origin}) ∧
      ¬ ∃ e : PointedBasedEmbedding affineLine 1 1 baseT,
        e.L = SheafOfModules.free (ULift.{0} (Fin 1)) ∧
          HEq e.t xEmbedding ∧ e.points = {pointOneSection} := by
  refine ⟨⟨pointedBasedEmbeddingX, HEq.rfl, rfl⟩, ?_⟩
  rintro ⟨⟨⟨M, hM, φ, hφ⟩, P, hcard, hdisj, hoff⟩, hMeq, hφeq, hPeq⟩
  dsimp only at hMeq hφeq hPeq
  subst hMeq hPeq
  obtain rfl := eq_of_heq hφeq
  set D := affineLineT.basicOpen (toAffineLineT (Polynomial.X - 1))
  -- the graph of `1` avoids `D`, so `x ·` would have to be invertible on `D`
  have havoid : ∀ σ ∈ ({pointOneSection} : Finset _),
      ∀ p, BasedEmbedding.graph affineLine σ p ∉ D := by
    intro σ hσ p hp
    obtain rfl := Finset.mem_singleton.1 hσ
    exact (graph_mem_basicOpen_iff 1 (Polynomial.X - 1) p).1 hp (by simp)
  have hpull := hoff D havoid
  have hres :=
    (NatIso.isIso_map_iff (Scheme.Modules.restrictFunctorIsoPullback D.ι) xEmbedding).2 hpull
  have hsub :=
    le_basicOpen_of_isIso_restrict_smulEnd D _
      (isIso_map_smulEnd_of_isIso_map_xEmbedding _ hres)
  -- but the origin lies in `D` and not in `D(x)`
  obtain ⟨p⟩ : Nonempty baseT.left :=
    inferInstanceAs (Nonempty (Spec ringQ))
  have hzero : BasedEmbedding.graph affineLine (pointSection 0) p ∈ D :=
    (graph_mem_basicOpen_iff 0 (Polynomial.X - 1) p).2 (by simp)
  exact (graph_mem_basicOpen_iff 0 Polynomial.X p).1 (hsub hzero) Polynomial.eval_X

section UnitGm

open MonoidalCategory
open CartesianMonoidalCategory
open scoped MonObj

/-- Composing the unit section with the projection to `𝔾_m` gives a map that factors
through the counit `ℚ[t^±] → ℚ`, `t ↦ 1`. -/
lemma unitSection_gm
    (Z : Over (Spec ringA1)) :
    ∃ k : Z.left ⟶ Spec ringQ,
      (unitSection gmA1 Z).left ≫
          pullback.fst gmA1.hom Z.hom ≫ pullback.fst gmQ.hom affineLine =
        k ≫ Spec.map (CommRingCat.ofHom
          (Bialgebra.counitAlgHom ℚ (LaurentPolynomial ℚ))) := by
  have hunit : (unitSection gmA1 Z).left ≫ pullback.fst gmA1.hom Z.hom =
      (toUnit Z ≫ η[gmA1]).left := by
    rw [← Over.fst_left, ← Over.comp_left,
      unitSection, lift_fst]
  refine ⟨(toUnit Z).left ≫
    (Functor.LaxMonoidal.ε (Over.pullback affineLine)).left ≫ pullback.fst _ _, ?_⟩
  rw [← Category.assoc, hunit]
  erw [Over.grpObjMkPullbackSnd_one]
  simp only [Category.assoc, Over.comp_left,
    Over.pullback_map_left]
  erw [pullback.lift_fst]
  rfl

end UnitGm

/-- The section `x = 1` factors through `Δ = V(x - 1)`, in terms of ideals. -/
lemma pointOne_le_ker :
    pointOne ≤ (pointSection 1).1.ker := by
  rw [Scheme.ker_of_isAffine]
  refine
    Scheme.IdealSheafData.le_of_isAffine ?_
  simp only [Scheme.IdealSheafData.ofIdealTop_ideal, pointOne]
  apply Ideal.map_mono
  refine (Ideal.span_singleton_le_iff_mem _).2 ?_
  rw [RingHom.mem_ker, pointSection,
    ← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality,
    CommRingCat.comp_apply]
  simp

/-- The point of `Δ_T = Δ ×_{𝔸¹} X_T` given by `x = 1`. -/
def pointOneDelta :
    baseT.left ⟶
      pullback pointOne.subschemeι (pullback.snd baseT.hom affineLine) :=
  pullback.lift
    ((pointSection 1).1.toImage ≫
      Scheme.IdealSheafData.inclusion pointOne_le_ker)
    (BasedEmbedding.graph affineLine
      (pointSection 1)) (by
      rw [Category.assoc,
        Scheme.IdealSheafData.inclusion_subschemeι,
        Scheme.Hom.toImage_imageι, BasedEmbedding.graph,
        pullback.lift_snd])

/-- `Δ + n x` contains the graph of `x = 1`. -/
lemma divisorIdeal_le_ker (m : ℕ) :
    Bun.divisorIdeal affineLine pointOne origin m ≤
      (BasedEmbedding.graph affineLine
        (pointSection 1)).ker := by
  have hker := Scheme.Hom.le_ker_comp pointOneDelta (pullback.snd
    pointOne.subschemeι (pullback.snd baseT.hom affineLine))
  rw [pointOneDelta, pullback.lift_snd] at hker
  refine le_trans ?_ hker
  refine Scheme.IdealSheafData.le_def.2 fun V => ?_
  simp only [Bun.divisorIdeal, id, Pi.mul_apply,
    Scheme.IdealSheafData.ideal_mul]
  exact Ideal.mul_le_left

/-- The section `Spec ℚ → Δ + n x` lifting the graph of `x = 1`. -/
def pointOneDivisor (m : ℕ) :
    baseT.left ⟶ divisorSubscheme m :=
  (BasedEmbedding.graph affineLine
      (pointSection 1)).toImage ≫
    Scheme.IdealSheafData.inclusion
      (divisorIdeal_le_ker m)

/-- Followed by the closed immersion into `X_T`, `pointOneDivisor` is the graph of
`x = 1`. -/
lemma pointOneDivisor_subschemeι (m : ℕ) :
    pointOneDivisor m ≫
        (Bun.divisorIdeal affineLine pointOne origin m).subschemeι =
      BasedEmbedding.graph affineLine
        (pointSection 1) := by
  unfold pointOneDivisor
  rw [Category.assoc,
    Scheme.IdealSheafData.inclusion_subschemeι,
    Scheme.Hom.toImage_imageι]

/-- Under `ΓSpecIso`, the map induced by `Spec.map f` on global sections is `f`. -/
lemma specMap_appTop_ΓSpecIso_inv
    {A B : CommRingCat.{0}} (φ : A ⟶ B) (a : A) :
    (Spec.map φ).appTop.hom
        ((Scheme.ΓSpecIso A).inv.hom a) =
      (Scheme.ΓSpecIso B).inv.hom
        (φ.hom a) := by
  rw [← CommRingCat.comp_apply,
    ← Scheme.ΓSpecIso_inv_naturality,
    CommRingCat.comp_apply]

/-- Exclusion (the trivialisation is data) for `X = 𝔸¹_ℚ`, `S = T = Spec ℚ`, `G = 𝔾_m`,
`Δ = {1}`, `x = 0`: whatever `n` is, the trivialisation `x + 2` carried by
`divisorTrivializationXPlusTwo n` differs from the unit trivialisation of the trivial bundle,
since at the point `1` of `Δ + n x` their values are `3` and `1`. When `n ≥ 1` the corresponding
points of `M_{Δ,n}(T)` are even non-isomorphic: the trivial bundle has automorphism group `ℚ^×`,
while `x + 2` is non-constant on `Δ + n x`. So `M_{Δ,n}(T)` is larger than its base point. This
would fail if the unit section were the only trivialisation allowed.
Catalogue: rt-def-stacks-m-n-scheme-m. -/
theorem xPlusTwoSection_ne_unit (m : ℕ) :
    (divisorTrivializationXPlusTwo m).triv ≠
      (trivialDivisorTrivialization affineLine gmA1
        pointOne baseT origin m).triv := by
  intro heq
  obtain ⟨k, hk⟩ :=
    unitSection_gm ((Over.pullback affineLine).obj baseT)
  -- equality of the trivialisations makes `x + 2` factor through the unit of `𝔾_m`
  have hfac : xPlusTwoToGm m =
      (Bun.divisorIdeal affineLine pointOne origin m).subschemeι ≫
        (unitSection gmA1
          ((Over.pullback affineLine).obj baseT)).left ≫
          pullback.fst gmA1.hom
            ((Over.pullback affineLine).obj baseT).hom ≫
            pullback.fst gmQ.hom
              affineLine := by
    rw [← divisorTrivializationXPlusTwo_triv_gm, heq]
    exact Category.assoc _ _ _
  have hpt : pointOneDivisor m ≫ xPlusTwoToGm m =
      BasedEmbedding.graph affineLine
        (pointSection 1) ≫ k ≫ Spec.map (CommRingCat.ofHom
          (Bialgebra.counitAlgHom ℚ (LaurentPolynomial ℚ))) := by
    rw [hfac, ← hk, ← pointOneDivisor_subschemeι m]
    exact (Category.assoc _ _ _).symm
  have hcounit :
      Bialgebra.counitAlgHom ℚ (LaurentPolynomial ℚ) (LaurentPolynomial.T 1) = 1 := by
    simp only [LaurentPolynomial.counit_T,
      Bialgebra.counitAlgHom_apply]
  have hcoord : (xPlusTwoHom m).hom (LaurentPolynomial.T 1) =
      (Bun.divisorIdeal affineLine pointOne
        origin m).subschemeι.appTop (toAffineLineT
          (Polynomial.X + 2)) := by
    rw [show LaurentPolynomial.T 1 =
        AddMonoidAlgebra.single (1 : ℤ) (1 : ℚ) from rfl, xPlusTwoHom_single,
      zpow_one, IsUnit.unit_spec]
  -- compare the pullbacks of the coordinate `t` to the point `1`
  have hval := congrArg (fun ψ : baseT.left ⟶ Spec ringGm => ψ.appTop.hom
    ((Scheme.ΓSpecIso ringGm).inv.hom (LaurentPolynomial.T 1))) hpt
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at hval
  rw [xPlusTwoToGm, Scheme.Hom.comp_appTop,
    CommRingCat.comp_apply,
    specMap_appTop_ΓSpecIso_inv, specMap_appTop_ΓSpecIso_inv,
    Scheme.toSpecΓ_appTop] at hval
  simp only [CommRingCat.hom_ofHom, AlgHom.coe_toRingHom, hcounit, hcoord, map_one] at hval
  erw [Iso.inv_hom_id_apply] at hval
  erw [← CommRingCat.comp_apply,
    ← Scheme.Hom.comp_appTop,
    pointOneDivisor_subschemeι, graph_appTop_toAffineLineT] at hval
  have hnum := congrArg (Scheme.ΓSpecIso ringQ).hom.hom hval
  rw [← CommRingCat.comp_apply, Iso.inv_hom_id, CommRingCat.id_apply, map_one] at hnum
  norm_num at hnum

/-- Exclusion (compatibility) in the same setting: a point of `M_Δ(T)` cannot have the unit
section as `triv 0` and the section `x + 2` as `triv 1`, because on `Δ` these restrict to `1` and
`3`. This would fail without the field `triv_compat`.
Catalogue: rt-def-stacks-m-n-scheme-m. -/
theorem not_exists_formalTrivialization_unit_xPlusTwo : ¬ ∃ b :
      Bun.FormalTrivialization affineLine gmA1 pointOne,
    b.toBun = trivialBun affineLine gmA1 baseT ∧
      HEq b.x origin ∧
      HEq (b.triv 0)
        (trivialDivisorTrivialization affineLine gmA1
          pointOne baseT origin 0).triv ∧
      HEq (b.triv 1)
        (xPlusTwoSection 1) := by
  rintro ⟨⟨E, σ, τ, hproj, hcompat⟩, hE, hσ, hτ₀, hτ₁⟩
  dsimp only at hE hσ hτ₀ hτ₁
  subst hE
  obtain rfl := eq_of_heq hσ
  have hunit := eq_of_heq hτ₀
  have hplus := eq_of_heq hτ₁
  have hzero := hcompat 0
  rw [hunit, hplus, inclusion_xPlusTwoSection] at hzero
  exact xPlusTwoSection_ne_unit 0 hzero

end ModelSanity

end AffineGrassmannian.FunctorOfPoints

end RT.Witnesses.AlgebraicGeometry
