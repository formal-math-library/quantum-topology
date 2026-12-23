import Canon.RepresentationTheory.GeometricLanglands.Satake.Orbit
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

noncomputable section

open WithConv HopfAlgebra RootPairing AlgebraicGeometry AlgebraicGeometry.AffineGrassmannian

namespace SatakeOrbitSanity

section Helpers

/-- Multiplication `R × R → R` is a perfect pairing. -/
instance mulIsPerfPair (R : Type*) [CommRing R] : (LinearMap.mul R R).IsPerfPair where
  bijective_left := ⟨fun a b h => by
      simpa only [LinearMap.mul_apply_apply, mul_one] using LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring (by simp only [LinearMap.mul_apply_apply, mul_one])⟩⟩
  bijective_right := ⟨fun a b h => by
      simpa only [LinearMap.flip_mul, LinearMap.mul_apply_apply, mul_one] using
        LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring
      (by simp only [LinearMap.flip_mul, LinearMap.mul_apply_apply, mul_one])⟩⟩

/-- The empty root pairing on `(R, R)`: the root datum of `𝔾_m` when `R = ℤ`. -/
def emptyPairing (R : Type*) [CommRing R] : RootPairing Empty R R R where
  toLinearMap := LinearMap.mul R R
  root := Function.Embedding.ofIsEmpty
  coroot := Function.Embedding.ofIsEmpty
  root_coroot_two i := i.elim
  reflectionPerm i := i.elim
  reflectionPerm_root i := i.elim
  reflectionPerm_coroot i := i.elim

/-- The empty base of the empty root pairing. -/
def emptyBase (R : Type*) [CommRing R] : (emptyPairing R).Base where
  support := ∅
  linearIndepOn_root := by simp only [Finset.coe_empty, linearIndepOn_empty]
  linearIndepOn_coroot := by simp only [Finset.coe_empty, linearIndepOn_empty]
  root_mem_or_neg_mem i := i.elim
  coroot_mem_or_neg_mem i := i.elim

/-- With no roots the big cell is the torus. -/
lemma bigCellMap_nil {k H X ι : Type} [CommRing k] [CommRing H] [HopfAlgebra k H]
    [AddCommGroup X] (torus : H →ₐ[k] AddMonoidAlgebra k X) (u : ι → (H →ₐ[k] Polynomial k))
    (h : H) : bigCellMap torus u [] [] h = MvPolynomial.C (torus h) := by
  simp only [bigCellMap, List.map_nil, List.prod_nil, one_mul, mul_one]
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
    SplitReductiveGroup k (AddMonoidAlgebra k ℤ) Empty ℤ ℤ where
  rootDatum := emptyPairing ℤ
  torus := BialgHom.id k _
  torus_surjective x := ⟨x, rfl⟩
  exists_rootHom := ⟨fun i => i.elim, fun i => i.elim, fun i => i.elim, emptyBase ℤ, [], [],
    List.nodup_nil, List.nodup_nil, fun i => i.elim, fun i => i.elim,
    fun x y hxy => MvPolynomial.C_injective _ _
      ((bigCellMap_nil _ _ x).symm.trans (hxy.trans (bigCellMap_nil _ _ y))),
    1, by simp only [map_one, isUnit_one], fun a => by
      obtain ⟨c, rfl⟩ := MvPolynomial.C_surjective Empty a
      exact ⟨c, 0, by rw [pow_zero, mul_one, bigCellMap_nil]; rfl⟩⟩

/-- The uniformiser `t ∈ 𝔾_m(k((t))) = k((t))ˣ`, the point `T ↦ t`. -/
def uniformizer (k : Type) [CommRing k] : LoopGroup k (AddMonoidAlgebra k ℤ) k :=
  Points.ofAlgHom k _ (LaurentPolynomial.toLaurentSeriesAlgHom k)

/-- `t ∉ 𝔾_m(k[[t]])`: the uniformiser is not a unit of `k[[t]]`. -/
lemma uniformizer_not_mem_range (k : Type) [CommRing k] [Nontrivial k] :
    uniformizer k ∉ (ArcGroup.toLoopGroup k (AddMonoidAlgebra k ℤ) k).range := by
  rintro ⟨g, hg⟩
  have hT := congrArg (fun u : LoopGroup k (AddMonoidAlgebra k ℤ) k =>
    (u : WithConv (AddMonoidAlgebra k ℤ →ₐ[k] LaurentSeries k)).ofConv
      (LaurentPolynomial.T 1)) hg
  let φ : AddMonoidAlgebra k ℤ →ₐ[k] PowerSeries k :=
    (g : WithConv (AddMonoidAlgebra k ℤ →ₐ[k] PowerSeries k)).ofConv
  change HahnSeries.ofPowerSeries ℤ k (φ (LaurentPolynomial.T 1)) =
    LaurentPolynomial.toLaurentSeriesAlgHom k (LaurentPolynomial.T 1) at hT
  have hc : PowerSeries.constantCoeff (φ (LaurentPolynomial.T 1)) = 0 := by
    have h1 := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) (φ (LaurentPolynomial.T 1)) 0
    rw [Nat.cast_zero, hT, PowerSeries.coeff_zero_eq_constantCoeff_apply] at h1
    rw [← h1, LaurentPolynomial.toLaurentSeriesAlgHom, LaurentPolynomial.T,
      AddMonoidAlgebra.lift_single]
    rw [Algebra.smul_def, map_one, one_mul]
    exact HahnSeries.coeff_single_of_ne (by decide)
  have hu : φ (LaurentPolynomial.T 1) * φ (LaurentPolynomial.T (-1)) = 1 := by
    rw [← map_mul, ← LaurentPolynomial.T_add]
    simp only [Int.reduceNeg, add_neg_cancel, LaurentPolynomial.T_zero, map_one]
  have := congrArg PowerSeries.constantCoeff hu
  simp only [Int.reduceNeg, map_mul, hc, zero_mul, PowerSeries.constantCoeff_one,
    zero_ne_one] at this

end Helpers

section General

variable {k : Type*} [CommRing k] {H : Type*} [CommRing H] [HopfAlgebra k H]
  {ι M N : Type*} [Finite ι] [AddCommGroup M] [AddCommGroup N] [Module.Finite ℤ M]
  [Module.Finite ℤ N]

/-- The zero cocharacter `𝔾_m → T` is `x ↦ ε(x)`, constant. -/
lemma cocharacter_zero_apply (G : SplitReductiveGroup k H ι M N) (x : AddMonoidAlgebra k M) :
    G.cocharacter 0 x = algebraMap k (LaurentPolynomial k) (Coalgebra.counit x) := by
  have key : (G.cocharacter 0 : AddMonoidAlgebra k M →ₐ[k] LaurentPolynomial k) =
      (Algebra.ofId k _).comp (Bialgebra.counitAlgHom k _) :=
    AddMonoidAlgebra.algHom_ext (fun m => by
      simp only [SplitReductiveGroup.cocharacter, map_zero, BialgHom.coe_toAlgHom,
        AddMonoidAlgebra.mapDomainBialgHom_single, LinearMap.toAddMonoidHom_coe,
        LinearMap.zero_apply, LaurentPolynomial.single_eq_C_mul_T, map_one,
        LaurentPolynomial.T_zero, mul_one, AlgHom.coe_comp, Function.comp_apply,
        Bialgebra.counitAlgHom_apply, AddMonoidAlgebra.isGroupLikeElem_single_one,
        IsGroupLikeElem.counit_eq_one]) (Subsingleton.elim _ _)
  exact AlgHom.congr_fun key x

/-- `t^0 = 1` in `G(K)`. -/
lemma tPow_cocharacter_zero (G : SplitReductiveGroup k H ι M N) :
    tPow k H ((G.cocharacter 0).comp G.torus) = 1 :=
  Units.ext (WithConv.ofConv_injective (AlgHom.ext fun h => by
    change LaurentPolynomial.toLaurentSeriesAlgHom k (G.cocharacter 0 (G.torus h)) = _
    rw [cocharacter_zero_apply, CoalgHomClass.counit_comp_apply]
    exact (LaurentPolynomial.toLaurentSeriesAlgHom k).commutes _))

/-- `G(O)` preserves each orbit `Orb_λ`. -/
lemma smul_mem_coweightOrbit (G : SplitReductiveGroup k H ι M N) (lam : N) (c : ArcGroup k H k)
    {x : AffineGrassmannian k H k} (hx : x ∈ coweightOrbit G lam) :
    ArcGroup.toLoopGroup k H k c • x ∈ coweightOrbit G lam := by
  obtain ⟨d, rfl⟩ := hx
  exact ⟨c * d, by simp only [map_mul, mul_assoc, MulAction.Quotient.smul_mk, smul_eq_mul]⟩

/-- Agreement: `Orb_λ` is the library's `cartanOrbit` of the cocharacter `λ : 𝔾_m → T ⊆ G`. -/
theorem coweightOrbit_eq_cartanOrbit (G : SplitReductiveGroup k H ι M N) (lam : N) :
    coweightOrbit G lam = cartanOrbit k H ((G.cocharacter lam).comp G.torus) :=
  rfl

/-- Degenerate case: `Orb_0` is the base point `G(O) ∈ Gr_G`. -/
theorem coweightOrbit_zero (G : SplitReductiveGroup k H ι M N) :
    coweightOrbit G 0 = {(QuotientGroup.mk 1 : AffineGrassmannian k H k)} := by
  ext x
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨g, rfl⟩
    change (QuotientGroup.mk (ArcGroup.toLoopGroup k H k g *
      tPow k H ((G.cocharacter 0).comp G.torus)) : AffineGrassmannian k H k) = QuotientGroup.mk 1
    rw [tPow_cocharacter_zero, mul_one]
    exact QuotientGroup.eq.mpr ⟨g⁻¹, by rw [map_inv, mul_one]⟩
  · rintro rfl
    refine ⟨1, ?_⟩
    change (QuotientGroup.mk (ArcGroup.toLoopGroup k H k 1 *
      tPow k H ((G.cocharacter 0).comp G.torus)) : AffineGrassmannian k H k) = QuotientGroup.mk 1
    rw [tPow_cocharacter_zero, map_one, mul_one]

/-- For the untwisted `φ = id` and `γ = 1`: `x ∈ X(μ, 1)` iff the base point lies in `Gr_{≤μ}`
(`Inv(x, x) = 0`), whatever `x` is. -/
theorem mem_affineDeligneLusztigLocus_one_id (G : SplitReductiveGroup k H ι M N)
    (b : G.rootDatum.Base) (μ : N) (x : AffineGrassmannian k H k) :
    x ∈ affineDeligneLusztigLocus G b μ 1 id ↔
      (QuotientGroup.mk 1 : AffineGrassmannian k H k) ∈ orbitClosure G b μ := by
  have key : ∀ g : LoopGroup k H k, g⁻¹ • (1 : LoopGroup k H k) •
      id (QuotientGroup.mk g : AffineGrassmannian k H k) = QuotientGroup.mk 1 := fun g => by
    show g⁻¹ • (1 : LoopGroup k H k) • (QuotientGroup.mk g : AffineGrassmannian k H k) = _
    rw [one_smul, MulAction.Quotient.smul_mk, smul_eq_mul, inv_mul_cancel]
  constructor
  · rintro ⟨g, rfl, hg⟩
    rwa [key] at hg
  · intro h
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    exact ⟨g, rfl, by rwa [key]⟩

/-- For dominant `μ`, the base point lies in `X(μ, t^μ)` (`φ = id`): `Inv(1, t^μ) = μ`. -/
theorem one_mem_affineDeligneLusztigLocus_tPow (G : SplitReductiveGroup k H ι M N)
    (b : G.rootDatum.Base) (μ : N) (hμ : μ ∈ b.dominantCoweights) :
    (QuotientGroup.mk 1 : AffineGrassmannian k H k) ∈
      affineDeligneLusztigLocus G b μ (tPow k H ((G.cocharacter μ).comp G.torus)) id := by
  refine ⟨1, rfl, Set.mem_iUnion₂.mpr ⟨μ, ⟨hμ, by rw [sub_self]; exact zero_mem _⟩, 1, ?_⟩⟩
  show (QuotientGroup.mk (ArcGroup.toLoopGroup k H k 1 *
      tPow k H ((G.cocharacter μ).comp G.torus)) : AffineGrassmannian k H k) =
    (1 : LoopGroup k H k)⁻¹ • tPow k H ((G.cocharacter μ).comp G.torus) •
      (QuotientGroup.mk 1 : AffineGrassmannian k H k)
  rw [map_one, one_mul, inv_one, one_smul, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]

/-- Untwisted loci are translation-equivariant: `h · X(μ, γ) ⊆ X(μ, hγh⁻¹)`. -/
theorem smul_mem_affineDeligneLusztigLocus_id (G : SplitReductiveGroup k H ι M N)
    (b : G.rootDatum.Base) (μ : N) (γ h : LoopGroup k H k) {x : AffineGrassmannian k H k}
    (hx : x ∈ affineDeligneLusztigLocus G b μ γ id) :
    h • x ∈ affineDeligneLusztigLocus G b μ (h * γ * h⁻¹) id := by
  obtain ⟨g, rfl, hg⟩ := hx
  refine ⟨h * g, (MulAction.Quotient.smul_mk _ h g).symm, ?_⟩
  have e : (h * g)⁻¹ • (h * γ * h⁻¹) • id (h • (QuotientGroup.mk g : AffineGrassmannian k H k)) =
      g⁻¹ • γ • id (QuotientGroup.mk g : AffineGrassmannian k H k) := by
    simp only [id, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel_left, inv_mul_cancel,
      mul_one]
  rw [e]
  exact hg

/-- Characterisation: `[(g, x)] ∈ S_{λ,µ}` iff `gG(O) ∈ Orb_λ` and `x ∈ Orb_µ`, for every
representative `(g, x)`. -/
theorem mem_twistedStratum_iff (G : SplitReductiveGroup k H ι M N) (lam mu : N)
    (g : LoopGroup k H k) (x : AffineGrassmannian k H k) :
    (Quotient.mk (twistedProductSetoid k H) (g, x) : TwistedProduct k H) ∈
        twistedStratum G lam mu ↔
      (QuotientGroup.mk g : AffineGrassmannian k H k) ∈ coweightOrbit G lam ∧
        x ∈ coweightOrbit G mu := by
  constructor
  · rintro ⟨⟨g', x'⟩, ⟨h1, h2⟩, he⟩
    obtain ⟨c, e1, e2⟩ := Quotient.exact he
    change g = g' * ArcGroup.toLoopGroup k H k c at e1
    change x = (ArcGroup.toLoopGroup k H k c)⁻¹ • x' at e2
    change (QuotientGroup.mk g' : AffineGrassmannian k H k) ∈ coweightOrbit G lam at h1
    change x' ∈ coweightOrbit G mu at h2
    have hm : (QuotientGroup.mk g : AffineGrassmannian k H k) = QuotientGroup.mk g' :=
      QuotientGroup.eq.mpr ⟨c⁻¹, by rw [e1, map_inv, mul_inv_rev, inv_mul_cancel_right]⟩
    refine ⟨hm ▸ h1, ?_⟩
    rw [e2, ← map_inv]
    exact smul_mem_coweightOrbit G mu c⁻¹ h2
  · rintro ⟨h1, h2⟩
    exact ⟨(g, x), ⟨h1, h2⟩, rfl⟩

/-- The twisting: `[(c, x)] = [(1, cx)]` for `c ∈ G(O)`. -/
theorem mk_arc_eq (c : ArcGroup k H k) (x : AffineGrassmannian k H k) :
    (Quotient.mk (twistedProductSetoid k H) (ArcGroup.toLoopGroup k H k c, x) :
        TwistedProduct k H) =
      Quotient.mk (twistedProductSetoid k H) (1, ArcGroup.toLoopGroup k H k c • x) :=
  Quotient.sound ⟨c⁻¹, by simp only [map_inv, mul_inv_cancel], by simp only [map_inv, inv_inv]⟩

/-- Degenerate case: `S_{0,0}` is the single point `[(1, G(O))]`. -/
theorem twistedStratum_zero_zero (G : SplitReductiveGroup k H ι M N) :
    twistedStratum G 0 0 = {(Quotient.mk (twistedProductSetoid k H)
      (1, (QuotientGroup.mk 1 : AffineGrassmannian k H k)) : TwistedProduct k H)} := by
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨(mem_twistedStratum_iff G 0 0 1 _).mpr ?_, ?_⟩
  · rw [coweightOrbit_zero]
    exact ⟨Set.mem_singleton _, Set.mem_singleton _⟩
  · rintro _ ⟨⟨g, x⟩, ⟨hg, hx⟩, rfl⟩
    change (QuotientGroup.mk g : AffineGrassmannian k H k) ∈ coweightOrbit G 0 at hg
    change x ∈ coweightOrbit G 0 at hx
    rw [coweightOrbit_zero, Set.mem_singleton_iff] at hg hx
    subst hx
    obtain ⟨c, hc⟩ := QuotientGroup.eq.mp hg
    refine Quotient.sound ⟨c, ?_, ?_⟩
    · show (1 : LoopGroup k H k) = g * ArcGroup.toLoopGroup k H k c
      rw [hc, mul_one, mul_inv_cancel]
    · show (QuotientGroup.mk 1 : AffineGrassmannian k H k) =
        (ArcGroup.toLoopGroup k H k c)⁻¹ • QuotientGroup.mk 1
      rw [hc, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, mul_one, inv_inv]
      exact hg.symm

end General

section Torus

/-- For `G = 𝔾_m`, the point of the cocharacter `1 ∈ X_•(𝔾_m) = ℤ` is the class of the
uniformiser `t`. -/
theorem coweightPoint_splitTorus_one (k : Type) [CommRing k] :
    coweightPoint (splitTorus k) 1 =
      (QuotientGroup.mk (uniformizer k) : AffineGrassmannian k (AddMonoidAlgebra k ℤ) k) := by
  have e : (((splitTorus k).cocharacter 1).comp (splitTorus k).torus :
      AddMonoidAlgebra k ℤ →ₐ[k] LaurentPolynomial k) = AlgHom.id k _ :=
    AddMonoidAlgebra.algHom_ext (fun m => by
      show (splitTorus k).cocharacter 1 (AddMonoidAlgebra.single m 1) = AddMonoidAlgebra.single m 1
      rw [SplitReductiveGroup.cocharacter, AddMonoidAlgebra.mapDomainBialgHom_single]
      congr 1
      simp only [splitTorus, emptyPairing, LinearMap.flip_mul, LinearMap.toAddMonoidHom_coe,
        LinearMap.mul_apply_apply, one_mul]) (Subsingleton.elim _ _)
  simp only [coweightPoint, tPow, uniformizer]
  rw [e, AlgHom.comp_id]

/-- For `G = 𝔾_m`, the base point is not in `Orb_1`. -/
lemma one_not_mem_coweightOrbit_splitTorus_one (k : Type) [CommRing k] [Nontrivial k] :
    (QuotientGroup.mk 1 : AffineGrassmannian k (AddMonoidAlgebra k ℤ) k) ∉
      coweightOrbit (splitTorus k) 1 := by
  rintro ⟨c, hc⟩
  change ArcGroup.toLoopGroup k _ k c • coweightPoint (splitTorus k) 1 = QuotientGroup.mk 1 at hc
  rw [coweightPoint_splitTorus_one] at hc
  change (QuotientGroup.mk (ArcGroup.toLoopGroup k _ k c * uniformizer k) :
    AffineGrassmannian k (AddMonoidAlgebra k ℤ) k) = QuotientGroup.mk 1 at hc
  have h := QuotientGroup.eq.mp hc
  rw [mul_one] at h
  have h1 := (ArcGroup.toLoopGroup k (AddMonoidAlgebra k ℤ) k).range.inv_mem h
  rw [inv_inv] at h1
  exact uniformizer_not_mem_range k
    (((ArcGroup.toLoopGroup k (AddMonoidAlgebra k ℤ) k).range.mul_mem_cancel_left
      ⟨c, rfl⟩).mp h1)

/-- Non-instance: for `G = 𝔾_m` over a nontrivial ring, `Orb_1 ≠ Orb_0`. -/
theorem coweightOrbit_splitTorus_one_ne_zero (k : Type) [CommRing k] [Nontrivial k] :
    coweightOrbit (splitTorus k) 1 ≠ coweightOrbit (splitTorus k) 0 := by
  intro h
  apply one_not_mem_coweightOrbit_splitTorus_one k
  rw [h, coweightOrbit_zero]
  exact Set.mem_singleton _

/-- For `G = 𝔾_m` (no roots, `Gr_{≤1} = Orb_1`), the affine Springer fibre of `γ = 1`
above the coweight `1` is empty. -/
theorem affineDeligneLusztigLocus_splitTorus_eq_empty (k : Type) [CommRing k] [Nontrivial k] :
    affineDeligneLusztigLocus (splitTorus k) (emptyBase ℤ) 1 1 id = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  replace hx := (mem_affineDeligneLusztigLocus_one_id (splitTorus k) (emptyBase ℤ) 1 x).mp hx
  obtain ⟨ν, ⟨-, hν⟩, hx⟩ := Set.mem_iUnion₂.mp hx
  have hpos : (splitTorus k).positiveCoroots (emptyBase ℤ) = ∅ :=
    Set.eq_empty_of_forall_notMem fun y ⟨i, _, _⟩ => i.elim
  rw [hpos, AddSubmonoid.closure_empty, AddSubmonoid.mem_bot, sub_eq_zero] at hν
  subst hν
  exact one_not_mem_coweightOrbit_splitTorus_one k hx

end Torus

end SatakeOrbitSanity
