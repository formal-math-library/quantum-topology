import Canon.AlgebraicGeometry.Motivic.WeightTwo
import Canon.Skein.Cluster.FockGoncharov.Ensemble
import Canon.Skein.Cluster.FockGoncharov.Scheme

noncomputable section

open AddCommGroup Additive TensorProduct Order CategoryTheory

universe u

namespace AddCommGroup.ExteriorSquare

/-- `f_* : Λ²A → Λ²B`, `a ∧ b ↦ f a ∧ f b`.
See more: fock-goncharov-moduli-local-systems, §14, unnumbered.
Catalogue: qt-def-motivic-avatar-of-the-weil-petersson-form. -/
def map {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) :
    ExteriorSquare A →+ ExteriorSquare B :=
  QuotientAddGroup.map _ _ (TensorProduct.map f.toIntLinearMap f.toIntLinearMap).toAddMonoidHom <|
    (AddSubgroup.closure_le _).2 fun _ ⟨a, b, h⟩ => AddSubgroup.subset_closure ⟨f a, f b, by
      simp only [h, map_add, LinearMap.toAddMonoidHom_coe, TensorProduct.map_tmul,
        AddMonoidHom.coe_toIntLinearMap]⟩

end AddCommGroup.ExteriorSquare

/-- `σ_* : K₂(F) → K₂(F')`, `{x, y} ↦ {σx, σy}`, for a field homomorphism `σ`.
See more: fock-goncharov-moduli-local-systems, §14, unnumbered, formula (1.26).
Catalogue: qt-def-weil-petersson-form. -/
def MilnorK2.map {F F' : Type*} [Field F] [Field F'] (σ : F →+* F') : MilnorK2 F →+ MilnorK2 F' :=
  QuotientAddGroup.map _ _ (TensorProduct.map (Units.map (σ : F →* F')).toAdditive.toIntLinearMap
      (Units.map (σ : F →* F')).toAdditive.toIntLinearMap).toAddMonoidHom <|
    (AddSubgroup.closure_le _).2 fun _ ⟨x, hx, h⟩ => AddSubgroup.subset_closure
      ⟨Units.map (σ : F →* F') x,
        fun e => hx (σ.injective (by rw [map_sub, map_one, map_zero]; exact e)), by
        simp only [h, LinearMap.toAddMonoidHom_coe, TensorProduct.map_tmul]
        congr 1
        exact congrArg ofMul (Units.ext (show σ (1 - (x : F)) = 1 - σ x by rw [map_sub, map_one]))⟩

namespace BlochGroup

/-- `σ_* : B₂(F) → B₂(F')`, `{x}₂ ↦ {σx}₂`, for a field homomorphism `σ`.
See more: fock-goncharov-moduli-local-systems, §14, unnumbered.
Catalogue: qt-def-motivic-avatar-of-the-weil-petersson-form. -/
def map {F F' : Type*} [Field F] [Field F'] (σ : F →+* F') : BlochGroup F →+ BlochGroup F' :=
  QuotientAddGroup.map _ _ (Finsupp.liftAddHom fun x : {x : Fˣ // x ≠ 1} =>
      zmultiplesHom _ (freeSymbol (σ ((x : Fˣ) : F)))) <|
    (AddSubgroup.closure_le _).2 <| by
      rintro _ ⟨p, hp, rfl⟩
      have hs : ∀ y : F, Finsupp.liftAddHom (fun x : {x : Fˣ // x ≠ 1} =>
          zmultiplesHom _ (freeSymbol (σ ((x : Fˣ) : F)))) (freeSymbol y) = freeSymbol (σ y) := by
        intro y
        by_cases hy : y ≠ 0 ∧ y ≠ 1
        · rw [freeSymbol, dif_pos hy, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply,
            one_zsmul]
          rfl
        · have h' : ¬(σ y ≠ 0 ∧ σ y ≠ 1) := fun h => hy
            ⟨fun e => h.1 (by rw [e, map_zero]), fun e => h.2 (by rw [e, map_one])⟩
          rw [freeSymbol, dif_neg hy, map_zero, freeSymbol, dif_neg h']
      have hd : ∀ a b : Fin 2 → F, det2 (fun c => σ (a c)) (fun c => σ (b c)) = σ (det2 a b) :=
        fun a b => by simp only [det2, map_sub, map_mul]
      have hc : ∀ a b c d : Fin 2 → F, crossRatio (fun i => σ (a i)) (fun i => σ (b i))
          (fun i => σ (c i)) (fun i => σ (d i)) = σ (crossRatio a b c d) :=
        fun a b c d => by simp only [crossRatio, hd, map_div₀, map_mul]
      refine AddSubgroup.subset_closure ⟨fun i c => σ (p i c), fun i j hij => ?_, ?_⟩
      · show det2 (fun c => σ (p i c)) (fun c => σ (p j c)) ≠ 0
        rw [hd]
        exact (map_ne_zero σ).2 (hp hij)
      · simp only [map_add, map_neg, map_sub, hs, hc]

end BlochGroup

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u}) [IsIntegral X]
  (hX : ∀ z : X, coheight z = 1 → IsDiscreteValuationRing (X.presheaf.stalk z))

/-- `H²(X, ℚ_M(2)) → K₂(Q(X)) ⊗ ℚ`, the base change of the inclusion (injective: `ℚ` is flat).
See more: fock-goncharov-moduli-local-systems, §14, unnumbered, formula (1.26).
Catalogue: qt-def-weil-petersson-form. -/
def weightTwoMotivicH2Rat.toK2 :
    X.weightTwoMotivicH2Rat hX →ₗ[ℚ] ℚ ⊗[ℤ] MilnorK2 X.functionField :=
  (AddMonoidHom.toIntLinearMap (X.weightTwoMotivicH2 hX).subtype).baseChange ℚ

/-- `H²(X, ℚ_M(2))^Γ`: the classes whose image in `K₂(Q(X)) ⊗ ℚ` is fixed by every `(ρ γ)^*`.
See more: fock-goncharov-moduli-local-systems, §14, unnumbered, formula (1.26).
Catalogue: qt-def-weil-petersson-form. -/
def weightTwoMotivicH2Rat.invariants {Γ : Type*} [Group Γ] (ρ : Γ →* Aut X) :
    Submodule ℚ (X.weightTwoMotivicH2Rat hX) :=
  ⨅ γ : Γ, haveI := Iso.isIso_hom (ρ γ)
    LinearMap.eqLocus ((AddMonoidHom.toIntLinearMap
      (MilnorK2.map (ρ γ).hom.functionFieldPullback.hom)).baseChange ℚ ∘ₗ toK2 X hX) (toK2 X hX)

/-- `d log : H²(X, ℚ_M(2)) → Ω²_{Q(X)/k}`, `q ⊗ w ↦ q · d log w` (`weightTwoMotivicH2.dlog`).
See more: fock-goncharov-moduli-local-systems, §14, unnumbered, formula (1.26).
Catalogue: qt-def-weil-petersson-form. -/
def weightTwoMotivicH2Rat.dlog (k : Type*) [Field k] [Algebra k X.functionField]
    [Algebra ℚ X.functionField] :
    X.weightTwoMotivicH2Rat hX →+ ⋀[X.functionField]^2 Ω[X.functionField⁄k] :=
  TensorProduct.liftAddHom (AddMonoidHom.mk' (fun q => AddMonoidHom.mk'
      (fun w => algebraMap ℚ X.functionField q • weightTwoMotivicH2.dlog X hX k w)
      fun _ _ => by rw [map_add, smul_add])
    fun _ _ => AddMonoidHom.ext fun _ => by
      simp only [AddMonoidHom.mk'_apply, map_add, add_smul, AddMonoidHom.add_apply]) <|
    fun r q w => by
      simp only [AddMonoidHom.mk'_apply]
      rw [map_zsmul, map_zsmul, smul_assoc, smul_comm]

end AlgebraicGeometry.Scheme

namespace ClusterAlgebra.Feed

variable {I : Type} [Fintype I] [DecidableEq I] {F : Type*} [Field F]

/-- `W_i = ∑_{a,b} ε̃_ab {A_a, A_b} ∈ K₂(F)` in the cluster coordinates `A` of the seed `i`.
See more: fock-goncharov-moduli-local-systems, §14, unnumbered, formula (1.26).
Catalogue: qt-def-weil-petersson-form. -/
def weilPeterssonK2 (i : Feed I) (A : I → Fˣ) : MilnorK2 F :=
  ∑ a, ∑ b, i.twoFormCoeff a b • MilnorK2.symbol (ofMul (A a)) (ofMul (A b))

/-- `W_i = ∑_{a,b} ε̃_ab A_a ∧ A_b ∈ Λ²F*`, the seed component of the motivic avatar.
See more: fock-goncharov-moduli-local-systems, §14, unnumbered.
Catalogue: qt-def-motivic-avatar-of-the-weil-petersson-form. -/
def weilPeterssonWedge (i : Feed I) (A : I → Fˣ) : ExteriorSquare (Additive Fˣ) :=
  ∑ a, ∑ b, i.twoFormCoeff a b • ExteriorSquare.wedge (ofMul (A a)) (ofMul (A b))

end ClusterAlgebra.Feed

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u}) [IsIntegral X]
  (hX : ∀ z : X, coheight z = 1 → IsDiscreteValuationRing (X.presheaf.stalk z))
  {Γ : Type*} [Group Γ] (ρ : Γ →* Aut X) {ι : Type*} {I : Type} [Fintype I]
  [DecidableEq I] (feed : ι → ClusterAlgebra.Feed I) (A : ι → I → X.functionFieldˣ)

/-- The Weil–Petersson class `W_{G,Ŝ} ∈ H²(X, ℚ_M(2))^Γ` of the cluster variety `X`: in the
coordinates `A t` of every seed `t` its image in `K₂ ⊗ ℚ` is `∑ ε̃_ab {A_a, A_b}`. There is at
least one seed (`[Nonempty ι]`): with none the pinning would be void.
See more: fock-goncharov-moduli-local-systems, §14, unnumbered, formula (1.26).
Catalogue: qt-def-weil-petersson-form. -/
structure WeilPeterssonClass [Nonempty ι] where
  /-- The class `W ∈ H²(X, ℚ_M(2))`. -/
  toClass : X.weightTwoMotivicH2Rat hX
  mem_invariants : toClass ∈ weightTwoMotivicH2Rat.invariants X hX ρ
  toK2_eq : ∀ t, weightTwoMotivicH2Rat.toK2 X hX toClass =
    (1 : ℚ) ⊗ₜ[ℤ] (feed t).weilPeterssonK2 (A t)

variable {X hX ρ feed A} in
/-- The Weil–Petersson form `Ω_{G,Ŝ} := d log W_{G,Ŝ} ∈ Ω²_{Q(X)/k}`.
See more: fock-goncharov-moduli-local-systems, §14, unnumbered, formula (1.26).
Catalogue: qt-def-weil-petersson-form. -/
def WeilPeterssonClass.form [Nonempty ι] (W : X.WeilPeterssonClass hX ρ feed A) (k : Type*)
    [Field k] [Algebra k X.functionField] [Algebra ℚ X.functionField] :
    ⋀[X.functionField]^2 Ω[X.functionField⁄k] :=
  weightTwoMotivicH2Rat.dlog X hX k W.toClass

/-- The motivic avatar `W ∈ H²_Γ(X, ℚ_M(2))` of `Ω`: a `Γ`-equivariant cocycle on the simplex of
seeds with values in `Γ(X;2) ⊗ ℚ`: `W_t = ∑ ε̃_ab A_a ∧ A_b` with `Res W_t = 0`, transitions
`δ b_st = W_t - W_s`, `b_rt = b_rs + b_st`, and `W_{γt} = γ W_t`, `b_{γs,γt} = γ b_st`. There is
at least one seed (`[Nonempty ι]`): the empty simplex is not contractible.
See more: fock-goncharov-moduli-local-systems, §14, unnumbered.
Catalogue: qt-def-motivic-avatar-of-the-weil-petersson-form. -/
structure WeilPeterssonAvatar [Nonempty ι] [IsNoetherian X] (C : X.WeightTwoMotivicComplex hX)
    [MulAction Γ ι] where
  /-- The transition `b_st ∈ B₂(Q(X)) ⊗ ℚ` from the seed `s` to the seed `t`. -/
  transition : ι → ι → ℚ ⊗[ℤ] BlochGroup X.functionField
  d₂_lift : ∀ t, C.d₂ ((1 : ℚ) ⊗ₜ[ℤ] (feed t).weilPeterssonWedge (A t)) = 0
  d₁_transition : ∀ s t, WeightTwoMotivicComplex.d₁ (X := X) (transition s t) =
    (1 : ℚ) ⊗ₜ[ℤ] (feed t).weilPeterssonWedge (A t) -
      (1 : ℚ) ⊗ₜ[ℤ] (feed s).weilPeterssonWedge (A s)
  transition_trans : ∀ r s t, transition r t = transition r s + transition s t
  map_lift : ∀ (γ : Γ) t, haveI := Iso.isIso_hom (ρ γ⁻¹)
    (1 : ℚ) ⊗ₜ[ℤ] (feed (γ • t)).weilPeterssonWedge (A (γ • t)) =
    (1 : ℚ) ⊗ₜ[ℤ] ExteriorSquare.map (Units.map ((ρ γ⁻¹).hom.functionFieldPullback.hom :
      X.functionField →* X.functionField)).toAdditive ((feed t).weilPeterssonWedge (A t))
  map_transition : ∀ (γ : Γ) s t, haveI := Iso.isIso_hom (ρ γ⁻¹)
    transition (γ • s) (γ • t) = (AddMonoidHom.toIntLinearMap
    (BlochGroup.map (ρ γ⁻¹).hom.functionFieldPullback.hom)).baseChange ℚ (transition s t)

end AlgebraicGeometry.Scheme
