import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy
import Canon.Lemmas.Skein.AlgebraHomOfLinear
import Canon.Lemmas.Skein.LinkingSign.Class

/-!
# The sign action of first cohomology on the skein algebra

Let `S` be a connected oriented surface.  A class `ε` in `H¹(S; ℤ/2)` has a value on each closed
curve of `S`, so it has one on each framed link `K` of the thickened surface: the sum of its values
on the components of `K`, projected to `S`.  Multiplying the class of `K` by `-1` to this power
respects the skein relations and the product.

## Main definitions and results

* `Published2.SkeinAlgebra.signAction o R A x`: the action of `H¹(S; ℤ/2)` on the Kauffman bracket
  skein algebra of `S` by automorphisms.
* `Published2.SkeinAlgebra.signAction_mk`: its value on the class of a framed link.
-/

open scoped Manifold ContDiff
open Skein

noncomputable section

namespace Published2.SkeinAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  [ConnectedSpace S]

/-- The value of the class `ε` on the framed link `K` of `S × ℝ`, as a sign: the product of the
values of `ε` on the components of `K`, projected to `S`. -/
private def sign {x : S} (ε : FundamentalGroup S x →* ℤˣ)
    (K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) : ℤˣ :=
  K.characterValue (x, 0) (ε.comp (FundamentalGroup.mapOfEq ContinuousMap.fst rfl))

private theorem sign_eq_prod {x : S} (ε : FundamentalGroup S x →* ℤˣ)
    {K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} {n : ℕ} {c : Fin n → C(Circle, S × ℝ)}
    (hc : K.HasCores c) {γ : Fin n → FundamentalGroup S x}
    (hγ : ∀ i, (γ i).RepresentsLoop (ContinuousMap.fst.comp (c i))) :
    sign ε K = ∏ i, ε (γ i) := by
  have : PathConnectedSpace (S × ℝ) :=
    ChartedSpace.pathConnectedSpace_of_modelWithCorners (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)
  choose δ hδ using fun i => FundamentalGroup.exists_representsLoop (x, (0 : ℝ)) (c i)
  rw [sign, hc.characterValue_eq hδ]
  refine Finset.prod_congr rfl fun i _ => ?_
  obtain ⟨a, ha⟩ := isConj_iff.1
    (((hδ i).map_of_eq ContinuousMap.fst (y := x) rfl).isConj (hγ i))
  rw [← ha, FramedLink.character_conj, MonoidHom.comp_apply]

private theorem sign_one {x : S} (K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) :
    sign (1 : FundamentalGroup S x →* ℤˣ) K = 1 := by
  obtain ⟨n, c, γ, hc, hγ⟩ := K.exists_hasCores_forall_representsLoop (x, 0)
  rw [sign, hc.characterValue_eq hγ]
  exact Finset.prod_eq_one fun _ _ => rfl

private theorem sign_mul {x : S} (ε ε' : FundamentalGroup S x →* ℤˣ)
    (K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) : sign (ε * ε') K = sign ε K * sign ε' K := by
  obtain ⟨n, c, γ, hc, hγ⟩ := K.exists_hasCores_forall_representsLoop (x, 0)
  rw [sign, sign, sign, hc.characterValue_eq hγ, hc.characterValue_eq hγ, hc.characterValue_eq hγ]
  exact Finset.prod_mul_distrib

private theorem sign_stack {x : S} (ε : FundamentalGroup S x →* ℤˣ)
    (K L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) : sign ε (K.stack L) = sign ε K * sign ε L := by
  have hd : Disjoint (K.stack ∅ : Set (S × ℝ)) (FramedLink.stack ∅ L : Set (S × ℝ)) := by
    rw [FramedLink.coe_stack, FramedLink.coe_stack, Set.disjoint_left]
    rintro p (⟨y, -, rfl⟩ | ⟨y, hy, -⟩) (⟨z, hz, -⟩ | ⟨z, -, hz⟩)
    · exact hz
    · exact (((congrArg Prod.snd hz).symm.trans_lt (Height.down_neg _)).trans (Height.up_pos _)).ne rfl
    · exact hy
    · exact hy
  rw [sign, sign, sign,
    ← FramedLink.characterValue_eq_of_isotopic (FramedLink.stack_empty_isotopic K),
    ← FramedLink.characterValue_eq_of_isotopic (FramedLink.empty_stack_isotopic L)]
  refine FramedLink.characterValue_union hd ?_ _ _
  simp [FramedLink.coe_stack]

variable [FiniteDimensional ℝ E]
  (o : Manifold.Orientation I S) (R : Type*) [CommRing R] (A : Rˣ) (x : S)

/-- The linear map that multiplies the class of each framed link by the sign of the link. -/
private def signLinear (ε : FundamentalGroup S x →* ℤˣ) :
    Skein.SkeinAlgebra o R A →ₗ[R] Skein.SkeinAlgebra o R A :=
  SkeinModule.lift (thickenedOrientation o) R A
    (fun K => sign ε K • SkeinModule.mk (thickenedOrientation o) R A K)
    (fun K K' h => by
      rw [sign, sign, FramedLink.characterValue_eq_of_isotopic h,
        SkeinModule.mk_eq_of_isotopic _ R A h])
    (fun K K₀ K' h => by
      obtain ⟨h₀, h'⟩ := FramedLink.characterValue_skeinTriple h (x, 0)
        (ε.comp (FundamentalGroup.mapOfEq ContinuousMap.fst rfl))
      rw [sign, sign, sign, h₀, h', SkeinModule.mk_skeinTriple _ R A h, smul_add, smul_comm,
        smul_comm (_ : ℤˣ)])
    (fun K K' h => by
      rw [sign, sign, FramedLink.characterValue_trivialUnion h, SkeinModule.mk_trivialUnion _ R A h,
        smul_neg, smul_comm])

private theorem signLinear_mk (ε : FundamentalGroup S x →* ℤˣ)
    (K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) :
    signLinear o R A x ε (SkeinModule.mk (thickenedOrientation o) R A K) =
      sign ε K • SkeinModule.mk (thickenedOrientation o) R A K :=
  SkeinModule.lift_mk ..

/-- The homomorphism of algebras that multiplies the class of each framed link by the sign of the
link. -/
private def signHom (ε : FundamentalGroup S x →* ℤˣ) :
    Skein.SkeinAlgebra o R A →ₐ[R] Skein.SkeinAlgebra o R A :=
  SkeinAlgebra.algHomOfLinear (signLinear o R A x ε)
    (by rw [signLinear_mk, sign, FramedLink.characterValue_empty, one_smul]; rfl)
    (fun K L => by
      rw [signLinear_mk, signLinear_mk, signLinear_mk, sign_stack, smul_mul_smul_comm,
        SkeinAlgebra.mk_mul_mk])

private theorem signHom_one (v : Skein.SkeinAlgebra o R A) : signHom o R A x 1 v = v := by
  refine LinearMap.congr_fun (f := signLinear o R A x 1) (g := LinearMap.id)
    (SkeinModule.hom_ext _ R A fun K => ?_) v
  rw [signLinear_mk, sign_one, one_smul, LinearMap.id_apply]

private theorem signHom_mul (ε ε' : FundamentalGroup S x →* ℤˣ) (v : Skein.SkeinAlgebra o R A) :
    signHom o R A x (ε * ε') v = signHom o R A x ε (signHom o R A x ε' v) := by
  refine LinearMap.congr_fun (f := signLinear o R A x (ε * ε'))
    (g := signLinear o R A x ε ∘ₗ signLinear o R A x ε') (SkeinModule.hom_ext _ R A fun K => ?_) v
  rw [LinearMap.comp_apply, signLinear_mk, signLinear_mk, Units.smul_def (sign ε' K), map_zsmul,
    ← Units.smul_def, signLinear_mk, smul_smul, sign_mul, mul_comm]

private theorem signHom_signHom (ε : FundamentalGroup S x →* ℤˣ) (v : Skein.SkeinAlgebra o R A) :
    signHom o R A x ε (signHom o R A x ε v) = v := by
  rw [← signHom_mul, show ε * ε = 1 from MonoidHom.ext fun g => Int.units_mul_self _, signHom_one]

/-- **The sign action** of the cohomology group `H¹(S; ℤ/2)` on the Kauffman bracket skein algebra
of the connected oriented surface `S`, by automorphisms of algebras.  A class `ε` multiplies the
class of each framed link `K` of `S × ℝ` by `(-1) ^ ε(K)`, where `ε(K)` is the sum of the values of
`ε` on the components of `K`, projected to `S`.

See more: bonahon-wong-representations-III p.6
See more: standard textbooks
Convention: `H¹(S; ℤ/2)` is written multiplicatively, as the group of the homomorphisms from the fundamental group at any base point `x` to `{1, -1}`; any commutative ring and unit. -/
def signAction : (FundamentalGroup S x →* ℤˣ) →*
    (Skein.SkeinAlgebra o R A ≃ₐ[R] Skein.SkeinAlgebra o R A) where
  toFun ε := AlgEquiv.ofAlgHom (signHom o R A x ε) (signHom o R A x ε)
    (AlgHom.ext (signHom_signHom o R A x ε)) (AlgHom.ext (signHom_signHom o R A x ε))
  map_one' := AlgEquiv.ext (signHom_one o R A x)
  map_mul' ε ε' := AlgEquiv.ext (signHom_mul o R A x ε ε')

variable {x} in
/-- The class `ε` multiplies the class of a framed link with core curves `c₁, …, cₙ` by the product
of the values of `ε` on elements of the fundamental group that represent the projections of these
curves to the surface. -/
theorem signAction_mk (ε : FundamentalGroup S x →* ℤˣ)
    {K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} {n : ℕ} {c : Fin n → C(Circle, S × ℝ)}
    (hc : K.HasCores c) {γ : Fin n → FundamentalGroup S x}
    (hγ : ∀ i, (γ i).RepresentsLoop (ContinuousMap.fst.comp (c i))) :
    signAction o R A x ε (SkeinModule.mk (thickenedOrientation o) R A K) =
      (∏ i, ε (γ i)) • SkeinModule.mk (thickenedOrientation o) R A K :=
  sign_eq_prod ε hc hγ ▸ signLinear_mk o R A x ε K

end Published2.SkeinAlgebra
