/-
Existence, uniqueness and surjectivity of the Johnson homomorphism.
-/
import Canon.Bridge.Proofs.Surface.BorderedIntersectionForm
import Canon.Bridge.Proofs.Surface.JohnsonRealisation
import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy
import Canon.Lemmas.GroupTheory.JohnsonGenerators
import Canon.Lemmas.Surface.JohnsonValue
import Canon.Lemmas.Surface.TypeCompact
import Canon.Surface.JohnsonHomomorphism.Statements

/-!
# The Johnson homomorphism exists, is unique and is surjective

In a boundary word basis the class of a diffeomorphism in the Torelli group is an automorphism of
a free group that fixes the word and is trivial on homology, so it has exactly one Johnson value;
the values add under composition.  Every wedge of three basis classes is, up to sign, the value of
an automorphism in the commutator subgroup of the stabiliser of the word, and such an
automorphism is induced modulo the term `2` by a diffeomorphism.

## Main results

* `Surface.existsUnique_isJohnsonHomomorphism_and_surjective_proved`
-/

open scoped Manifold ContDiff commutatorElement
open CategoryTheory AlgebraicTopology

noncomputable section

namespace Surface

section Assembly

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {g : ℕ} {x₀ : S}

/-- The first homology of the surface. -/
private abbrev firstHomology (X : Type) [TopologicalSpace X] : ModuleCat.{0} ℤ :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)

/-- The class of a loop. -/
private abbrev loopCls {X : Type} [TopologicalSpace X] (x : X) :
    Additive (FundamentalGroup X x) →+ firstHomology X :=
  Hurewicz.loopClass (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x

/-- The induced map on loops of a diffeomorphism that fixes the boundary. -/
private def loopMap (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S) (f : diffeoGroup o (∅ : Set S)) :
    FundamentalGroup S x₀ →* FundamentalGroup S x₀ :=
  FundamentalGroup.mapOfEq ((f : S ≃ₜ S) : C(S, S)) (f.2.1.2 x₀ hx₀)

private theorem loopMap_mul (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S) (f f' : diffeoGroup o (∅ : Set S)) :
    loopMap hx₀ (f * f') = (loopMap hx₀ f).comp (loopMap hx₀ f') :=
  (FundamentalGroup.mapOfEq_comp ((f' : S ≃ₜ S) : C(S, S)) ((f : S ≃ₜ S) : C(S, S))
    (f'.2.1.2 x₀ hx₀) (f.2.1.2 x₀ hx₀) ((f * f').2.1.2 x₀ hx₀)).symm

private theorem loopMap_eq_of_mk_eq (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S)
    {f f' : diffeoGroup o (∅ : Set S)}
    (h : (QuotientGroup.mk f : Mod o (∅ : Set S)) = QuotientGroup.mk f') :
    loopMap hx₀ f = loopMap hx₀ f' := by
  obtain ⟨F, hF, hs, h0, h1⟩ := Mod.mk_eq_mk_iff.1 h
  refine FundamentalGroup.mapOfEq_eq_of_homotopicRel ⟨⟨⟨⟨fun p => F (p.1 : ℝ) p.2, ?_⟩, ?_, ?_⟩,
    ?_⟩⟩ _ _
  · exact hs.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  · intro x
    simp [h0]
  · intro x
    simp [h1]
  · intro t x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ((hF t).1.2 _ hx₀).trans (f.2.1.2 _ hx₀).symm

/-- The class of the image of a loop is the image of its class. -/
private theorem cls_loopMap (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S) (f : diffeoGroup o (∅ : Set S))
    (a : FundamentalGroup S x₀) :
    loopCls x₀ (Additive.ofMul (loopMap hx₀ f a)) =
      (torelliGroup.diffeoAction o f).hom.hom (loopCls x₀ (Additive.ofMul a)) := by
  suffices key : ∀ (u : C(S, S)) {y : S} (hy : u x₀ = y),
      loopCls y (Additive.ofMul (FundamentalGroup.mapOfEq u hy a)) =
        (torelliGroup.homology.map (TopCat.ofHom u)).hom (loopCls x₀ (Additive.ofMul a)) from
    key _ (f.2.1.2 x₀ hx₀)
  intro u y hy
  subst hy
  rw [FundamentalGroup.mapOfEq_rfl_apply]
  exact (Hurewicz.loopClass_map _ u x₀ (Additive.ofMul a)).symm

section Free

variable {A : Type*} [AddCommGroup A] [Module ℤ A]
  {hF : FreeGroup (Fin g ⊕ Fin g) →* Multiplicative A} {Q : LinearMap.BilinForm ℤ A} {k : ℤ}

/-- Generating classes on which the form is plus or minus the symplectic one form a basis. -/
private theorem exists_basis_of_symplectic (hk : k * k = 1)
    (hsurj : ∀ b, ∃ a, (hF a).toAdd = b)
    (hQv : ∀ x y, Q (hF (FreeGroup.of x)).toAdd (hF (FreeGroup.of y)).toAdd =
      k * symplecticSum (Pi.single x 1) (Pi.single y 1)) :
    ∃ c : Module.Basis (Fin g ⊕ Fin g) ℤ A, ∀ x, (hF (FreeGroup.of x)).toAdd = c x := by
  classical
  set v : Fin g ⊕ Fin g → A := fun x => (hF (FreeGroup.of x)).toAdd
  have hli : LinearIndependent ℤ v := by
    refine Fintype.linearIndependent_iff.2 fun a ha x => ?_
    have h := fun y => congrArg (fun z => k * Q z (v y)) ha
    simp only [map_sum, LinearMap.coe_sum, Finset.sum_apply, map_smul, LinearMap.smul_apply,
      map_zero, LinearMap.zero_apply, mul_zero, v, hQv, smul_eq_mul, Finset.mul_sum] at h
    rcases x with i | i
    · have h' := h (.inr i)
      rw [Finset.sum_eq_single (.inl i)] at h'
      · rw [symplecticSum_single, mul_one, mul_left_comm, hk, mul_one] at h'
        exact h'
      · rintro (j | j) - hj <;> simp_all [symplecticSum, Pi.single_apply]
      · simp
    · have h' := h (.inl i)
      rw [Finset.sum_eq_single (.inr i)] at h'
      · have hJ : symplecticSum (Pi.single (Sum.inr i : Fin g ⊕ Fin g) 1) (Pi.single (.inl i) 1) =
            -1 := by simp [symplecticSum, Pi.single_apply]
        rw [hJ, mul_neg_one, mul_neg, mul_neg, mul_left_comm, hk, mul_one, neg_eq_zero] at h'
        exact h'
      · rintro (j | j) - hj <;> simp_all [symplecticSum, Pi.single_apply]
      · simp
  have hspan : ⊤ ≤ Submodule.span ℤ (Set.range v) := fun b _ => by
    obtain ⟨a, rfl⟩ := hsurj b
    induction a using FreeGroup.induction_on with
    | C1 => simp
    | of x => exact Submodule.subset_span ⟨x, rfl⟩
    | inv_of x hx => rw [map_inv, toAdd_inv]; exact neg_mem (hx trivial)
    | mul p q hp hq => rw [map_mul, toAdd_mul]; exact add_mem (hp trivial) (hq trivial)
  exact ⟨Module.Basis.mk hli hspan, fun x => (Module.Basis.mk_apply hli hspan x).symm⟩

variable (c : Module.Basis (Fin g ⊕ Fin g) ℤ A) (hc : ∀ x, (hF (FreeGroup.of x)).toAdd = c x)

include c hc in
/-- An endomorphism with a value is trivial on the abelianisation. -/
private theorem IsJohnsonValue.toAdd_apply
    {θ : FreeGroup (Fin g ⊕ Fin g) →* FreeGroup (Fin g ⊕ Fin g)} {t : ⋀[ℤ]^3 A}
    (ht : IsJohnsonValue (fun a => (hF a).toAdd) Q θ t)
    (a : FreeGroup (Fin g ⊕ Fin g)) : (hF (θ a)).toAdd = (hF a).toAdd := by
  obtain ⟨n, y, z, hy, -⟩ := ht a
  have hp : (List.ofFn fun i => ⁅y i, z i⁆).prod ∈
      (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 1 := by
    refine list_prod_mem fun b hb => ?_
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hb
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have h1 := mul_mem (Subgroup.lowerCentralSeries_antitone _ one_le_two hy) hp
  rw [inv_mul_cancel_right] at h1
  have h := (mem_lowerCentralSeries_one_iff c hc _).1 h1
  rwa [map_mul, map_inv, toAdd_mul, toAdd_inv, ← sub_eq_add_neg, sub_eq_zero] at h

/-- `Matrix.J` is the negative of the symplectic product of the generators. -/
private theorem matrixJ_eq (p q : Fin g ⊕ Fin g) :
    Matrix.J (Fin g) ℤ p q = -symplecticSum (Pi.single p 1) (Pi.single q 1) := by
  classical
  rcases p with p | p <;> rcases q with q | q <;> rcases eq_or_ne q p with rfl | hne <;>
    simp [Matrix.J, Matrix.one_apply, symplecticSum, Pi.single_apply, *] <;> aesop

include c hc in
/-- Every wedge of three classes is, up to the sign `k`, the value of whatever agrees modulo the
term `2` with some product of commutators of automorphisms fixing the boundary word. -/
private theorem exists_mem_commutator_isJohnsonValue (hk : k * k = 1)
    (hQ : ∀ x y, Q (c x) (c y) = k * symplecticSum (Pi.single x 1) (Pi.single y 1))
    (i j l : Fin g ⊕ Fin g) :
    ∃ α ∈ ⁅MulAction.stabilizer (MulAut (FreeGroup (Fin g ⊕ Fin g))) (surfaceRelator g),
        MulAction.stabilizer (MulAut (FreeGroup (Fin g ⊕ Fin g))) (surfaceRelator g)⁆,
      ∀ θ : FreeGroup (Fin g ⊕ Fin g) →* FreeGroup (Fin g ⊕ Fin g),
        (∀ z, (θ z : FreeGroup (Fin g ⊕ Fin g) ⧸
          (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 2) = α z) →
        IsJohnsonValue (fun a => (hF a).toAdd) Q θ
          (k • exteriorPower.ιMulti ℤ 3 ![c i, c j, c l]) := by
  obtain ⟨α, hα, hd⟩ := Johnson.exists_mem_commutator_displacement i l j
  refine ⟨α, hα, fun θ hθ => isJohnsonValue_smul_of_generators c hc hQ hk fun y => ?_⟩
  set L := (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 2
  have hcen : ∀ (a b : FreeGroup (Fin g ⊕ Fin g)) (n : ℤ)
      (w : FreeGroup (Fin g ⊕ Fin g) ⧸ L),
      Commute ((⁅a, b⁆ : FreeGroup (Fin g ⊕ Fin g)) : FreeGroup (Fin g ⊕ Fin g) ⧸ L) w →
      Commute (((⁅a, b⁆ : FreeGroup (Fin g ⊕ Fin g)) : FreeGroup (Fin g ⊕ Fin g) ⧸ L) ^ n) w :=
    fun _ _ n _ h => h.zpow_left n
  have hcen' : ∀ (a b : FreeGroup (Fin g ⊕ Fin g)) (w : FreeGroup (Fin g ⊕ Fin g) ⧸ L),
      Commute ((⁅a, b⁆ : FreeGroup (Fin g ⊕ Fin g)) : FreeGroup (Fin g ⊕ Fin g) ⧸ L) w :=
    fun a b w => (Subgroup.mem_center_iff.1
      (Subgroup.lowerCentralSeries_le_center_of_succ_eq_bot
        (Subgroup.lowerCentralSeries_quotient_eq_bot _ 2)
        (Subgroup.map_mem_lowerCentralSeries (QuotientGroup.mk' L) le_top
          (Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)))) w).symm
  have hswap : ∀ (a b : FreeGroup (Fin g ⊕ Fin g)) (n : ℤ),
      ((⁅a, b⁆ : FreeGroup (Fin g ⊕ Fin g)) : FreeGroup (Fin g ⊕ Fin g) ⧸ L) ^ (-n) =
        ((⁅b, a⁆ : FreeGroup (Fin g ⊕ Fin g)) : FreeGroup (Fin g ⊕ Fin g) ⧸ L) ^ n :=
    fun a b n => by
      rw [← commutatorElement_inv b a, QuotientGroup.mk_inv, inv_zpow, zpow_neg, inv_inv]
  have h1 := hd y
  rw [QuotientGroup.mk_mul, ← hθ, ← QuotientGroup.mk_mul, matrixJ_eq, matrixJ_eq, matrixJ_eq,
    hswap, hswap, hswap] at h1
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, h1,
    QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_zpow, QuotientGroup.mk_zpow,
    QuotientGroup.mk_zpow, mul_inv_eq_one, mul_assoc, mul_assoc]
  exact congrArg (_ * ·) (hcen _ _ _ _ (hcen' _ _ _)).eq

end Free

variable (o) in
/-- The reading of the Johnson values in a boundary word basis with the form `±` symplectic. -/
private theorem existsUnique_and_surjective_of_basis [PathConnectedSpace S]
    (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S)
    (E : FundamentalGroup S x₀ ≃* FreeGroup (Fin g ⊕ Fin g)) (γ : Path x₀ x₀)
    (hγ : ∀ t, γ t ∈ (𝓡∂ 2).boundary S)
    (hE : E (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = surfaceRelator g)
    (hreal : ∀ α ∈ ⁅MulAction.stabilizer (MulAut (FreeGroup (Fin g ⊕ Fin g))) (surfaceRelator g),
        MulAction.stabilizer (MulAut (FreeGroup (Fin g ⊕ Fin g))) (surfaceRelator g)⁆,
      ∃ f : diffeoGroup o (∅ : Set S), ∀ z,
        (E (loopMap hx₀ f z) : FreeGroup (Fin g ⊕ Fin g) ⧸
            (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 2) = α (E z))
    (Q : LinearMap.BilinForm ℤ (firstHomology S))
    (hQ : Manifold.IsHomologyIntersectionForm o (k := 1) Q)
    (huniq : ∀ Q', Manifold.IsHomologyIntersectionForm o (k := 1) Q' → Q' = Q) {k : ℤ}
    (hk : k * k = 1)
    (hQv : ∀ x y, Q (loopCls x₀ (Additive.ofMul (E.symm (FreeGroup.of x))))
        (loopCls x₀ (Additive.ofMul (E.symm (FreeGroup.of y)))) =
      k * symplecticSum (Pi.single x 1) (Pi.single y 1)) :
    (∃! τ, IsJohnsonHomomorphism o x₀ hx₀ τ) ∧
      ∀ τ, IsJohnsonHomomorphism o x₀ hx₀ τ → Function.Surjective τ := by
  classical
  -- loops compose as paths, so the group is the opposite one
  let e : (FundamentalGroup S x₀)ᵐᵒᵖ ≃* FreeGroup (Fin g ⊕ Fin g) :=
    (MulEquiv.inv' (FundamentalGroup S x₀)).symm.trans E
  let hP : (FundamentalGroup S x₀)ᵐᵒᵖ →* Multiplicative (firstHomology S) :=
    MonoidHom.mk' (fun x => Multiplicative.ofAdd (loopCls x₀ (Additive.ofMul x.unop))) fun x y => by
      rw [← ofAdd_add, MulOpposite.unop_mul, ofMul_mul, map_add, add_comm]
  let hF : FreeGroup (Fin g ⊕ Fin g) →* Multiplicative (firstHomology S) :=
    hP.comp e.symm.toMonoidHom
  have hv : ∀ x, (hF (FreeGroup.of x)).toAdd =
      -loopCls x₀ (Additive.ofMul (E.symm (FreeGroup.of x))) := fun x => by
    rw [← map_neg, ← ofMul_inv]
    rfl
  have hQF : ∀ x y, Q (hF (FreeGroup.of x)).toAdd (hF (FreeGroup.of y)).toAdd =
      k * symplecticSum (Pi.single x 1) (Pi.single y 1) := fun x y => by
    rw [hv, hv, map_neg, map_neg, LinearMap.neg_apply, neg_neg, hQv]
  obtain ⟨c, hc⟩ := exists_basis_of_symplectic hk (fun b => by
    obtain ⟨a, rfl⟩ := Hurewicz.loopClass_surjective (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x₀ b
    exact ⟨e (MulOpposite.op a.toMul), by simp [hF, hP]⟩) hQF
  have hQb : ∀ x y, Q (c x) (c y) = k * symplecticSum (Pi.single x 1) (Pi.single y 1) :=
    fun x y => by rw [← hc, ← hc, hQF]
  -- the endomorphism of the free group of a diffeomorphism
  let θ : diffeoGroup o (∅ : Set S) → (FreeGroup (Fin g ⊕ Fin g) →* FreeGroup (Fin g ⊕ Fin g)) :=
    fun f => E.toMonoidHom.comp ((loopMap hx₀ f).comp E.symm.toMonoidHom)
  have hθe : ∀ f x, e (MulOpposite.op (loopMap hx₀ f x.unop)) = θ f (e x) := fun f x => by
    simp [e, θ, map_inv]
  have hval : ∀ f t, IsJohnsonValue
      (fun x : (FundamentalGroup S x₀)ᵐᵒᵖ => loopCls x₀ (Additive.ofMul x.unop)) Q
      (fun x => MulOpposite.op (loopMap hx₀ f x.unop)) t ↔
      IsJohnsonValue (fun a => (hF a).toAdd) Q (θ f) t := fun f t =>
    isJohnsonValue_iff_of_mulEquiv e (fun x => by simp [hF, hP]) (hθe f)
  have hζ : ∀ f, θ f (surfaceRelator g) = surfaceRelator g := fun f => by
    simp only [θ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ← hE,
      MulEquiv.symm_apply_apply]
    refine congrArg E ?_
    rw [loopMap, FundamentalGroup.mapOfEq_apply, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_cast]
    exact congrArg _ (Path.ext (funext fun t => f.2.1.2 _ (hγ t)))
  -- membership in the Torelli group
  have hmem : ∀ f : diffeoGroup o (∅ : Set S),
      (QuotientGroup.mk f : Mod o (∅ : Set S)) ∈ torelliGroup o ↔
        ∀ a, (hF (θ f a)).toAdd = (hF a).toAdd := by
    intro f
    have hcomm : ∀ a, (hF (θ f a)).toAdd =
        (torelliGroup.diffeoAction o f).hom.hom (hF a).toAdd := fun a => by
      obtain ⟨x, rfl⟩ := e.surjective a
      rw [← hθe]
      simp [hF, hP, cls_loopMap]
      rfl
    simp only [hcomm]
    change torelliGroup.diffeoAction o f = 1 ↔ _
    refine ⟨fun h a => by rw [h]; rfl, fun h => ?_⟩
    ext : 1
    refine ModuleCat.hom_ext (c.ext fun x => ?_)
    rw [← hc]
    exact h _
  have hexists : ∀ φ : torelliGroup o, ∃ t : ⋀[ℤ]^3 (firstHomology S),
      ∀ f : diffeoGroup o (∅ : Set S), (QuotientGroup.mk f : Mod o (∅ : Set S)) = φ →
        IsJohnsonValue (fun a => (hF a).toAdd) Q (θ f) t := by
    rintro ⟨φ, hφ⟩
    obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
    obtain ⟨t, ht⟩ := exists_isJohnsonValue c hc hk hQb ((hmem f).1 hφ) (hζ f)
    refine ⟨t, fun f' hf' => ?_⟩
    rwa [show θ f' = θ f by simp only [θ, loopMap_eq_of_mk_eq hx₀ hf']]
  choose T hT using hexists
  have hTmul : ∀ φ ψ, T (φ * ψ) = T φ + T ψ := by
    intro φ ψ
    obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective (φ : Mod o (∅ : Set S))
    obtain ⟨f', hf'⟩ := QuotientGroup.mk_surjective (ψ : Mod o (∅ : Set S))
    have h := hT (φ * ψ) (f * f') (by rw [QuotientGroup.mk_mul, hf, hf']; rfl)
    rw [show θ (f * f') = (θ f).comp (θ f') from MonoidHom.ext fun a => by
      simp [θ, loopMap_mul]] at h
    exact h.eq c hc hk hQb ((hT φ f hf).comp c hc (hT ψ f' hf'))
  let τ : torelliGroup o →* Multiplicative (⋀[ℤ]^3 (firstHomology S)) :=
    MonoidHom.mk' (fun φ => Multiplicative.ofAdd (T φ)) fun φ ψ => by rw [hTmul]; rfl
  have hτ : IsJohnsonHomomorphism o x₀ hx₀ τ :=
    ⟨Q, hQ, fun φ f hf => (hval f _).2 (hT φ f hf)⟩
  have heq : ∀ τ', IsJohnsonHomomorphism o x₀ hx₀ τ' → τ' = τ := by
    rintro τ' ⟨Q', hQ', h⟩
    rw [huniq Q' hQ'] at h
    refine MonoidHom.ext fun φ => ?_
    obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective (φ : Mod o (∅ : Set S))
    exact Multiplicative.toAdd.injective
      (((hval f _).1 (h φ f hf)).eq c hc hk hQb (hT φ f hf))
  refine ⟨⟨τ, hτ, heq⟩, fun τ' hτ' => ?_⟩
  rw [heq τ' hτ']
  -- every wedge of three classes of generators is a value
  have hwedge : ∀ i j l, Multiplicative.ofAdd (k • exteriorPower.ιMulti ℤ 3 ![c i, c j, c l]) ∈
      τ.range := by
    intro i j l
    obtain ⟨α, hα, hval1⟩ := exists_mem_commutator_isJohnsonValue c hc hk hQb i j l
    obtain ⟨f, hf⟩ := hreal α hα
    have hv1 := hval1 (θ f) fun z => (hf (E.symm z)).trans (by rw [E.apply_symm_apply])
    have hmemf : (QuotientGroup.mk f : Mod o (∅ : Set S)) ∈ torelliGroup o :=
      (hmem f).2 (hv1.toAdd_apply c hc)
    exact ⟨⟨_, hmemf⟩, congrArg Multiplicative.ofAdd
      ((hT ⟨_, hmemf⟩ f rfl).eq c hc hk hQb hv1)⟩
  -- these wedges generate
  let : LinearOrder (Fin g ⊕ Fin g) := linearOrderOfSTO WellOrderingRel
  have hsmul : ∀ (n : ℤ) (x : ⋀[ℤ]^3 (firstHomology S)), Multiplicative.ofAdd x ∈ τ.range →
      Multiplicative.ofAdd (n • x) ∈ τ.range := fun n x hx => by
    rw [← Int.cast_id (n := n), Int.cast_smul_eq_zsmul, ofAdd_zsmul]
    exact zpow_mem hx n
  suffices h : ∀ x : ⋀[ℤ]^3 (firstHomology S), Multiplicative.ofAdd x ∈ τ.range from
    fun t => h (Multiplicative.toAdd t)
  intro x
  have hx : x ∈ Submodule.span ℤ (Set.range (exteriorPower.ιMulti_family ℤ 3 c)) :=
    (exteriorPower.ιMulti_family_span_of_span ℤ c.span_eq).ge trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, rfl⟩ := hx
    obtain ⟨i, hi⟩ : ∃ i : Fin 3 → Fin g ⊕ Fin g, exteriorPower.ιMulti_family ℤ 3 c s =
        exteriorPower.ιMulti ℤ 3 (c ∘ i) := ⟨_, rfl⟩
    rw [hi, show c ∘ i = ![c (i 0), c (i 1), c (i 2)] by ext r; fin_cases r <;> rfl]
    have h := hsmul k _ (hwedge (i 0) (i 1) (i 2))
    rwa [smul_smul, hk, one_smul] at h
  | zero => rw [ofAdd_zero]; exact one_mem _
  | add x y _ _ hx hy => rw [ofAdd_add]; exact mul_mem hx hy
  | smul n x _ hx => exact hsmul n x hx

end Assembly

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) {g : ℕ}

/-- **Surjectivity of the Johnson homomorphism.**

Route: the value of a mapping class is read on the free group of a boundary word basis
(`Surface.exists_boundaryWordBasis`), where it exists because the automorphism fixes the word
(`Surface.exists_isJohnsonValue`).  Every `a ∧ b ∧ c` is the value of an automorphism in the
commutator subgroup of the stabiliser of the word
(`Surface.Johnson.exists_mem_commutator_displacement`), which is realised modulo the term `2` by a
diffeomorphism of the capped closed surface that fixes a disc, by the theorem of Dehn, Nielsen and
Baer (`Surface.IsOfType.exists_diffeoGroup_eqOn_disc_map_eq`).

Departure: Johnson starts from the values of twists along bounding pairs and moves them by the
symplectic group; here the first values and the moves are automorphisms of the free group. -/
theorem existsUnique_isJohnsonHomomorphism_and_surjective_proved (hS : IsOfType S g 1 0)
    (hg : 3 ≤ g) (x₀ : S) (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S) :
    (∃! τ, IsJohnsonHomomorphism o x₀ hx₀ τ) ∧
      ∀ τ, IsJohnsonHomomorphism o x₀ hx₀ τ → Function.Surjective τ := by
  have := hS.pathConnectedSpace
  obtain ⟨E, b, hb, hbi, hrange, hE, hreal⟩ :=
    exists_boundaryWordBasis o (by omega : 1 ≤ g) hS hx₀
  obtain ⟨Q, hQ, huniq, k, hk, hQv⟩ :=
    hS.exists_isHomologyIntersectionForm_of_boundaryWord o b hbi hrange hb E hE
  exact existsUnique_and_surjective_of_basis o hx₀ E
    ((FundamentalGroup.circleLoop b).cast hb.symm hb.symm)
    (fun t => by rw [← hrange]; exact ⟨_, rfl⟩) hE hreal Q hQ huniq hk hQv

end Surface
