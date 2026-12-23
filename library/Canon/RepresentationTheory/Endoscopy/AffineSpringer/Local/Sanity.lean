import Canon.RepresentationTheory.Endoscopy.AffineSpringer.Local

noncomputable section

universe u

open CategoryTheory Limits Opposite WithConv HopfAlgebra AlgebraicGeometry AlgebraicGroup
open scoped TensorProduct

namespace AffineSpringerLocalSanity

/-- `Spec B` is disconnected when `B` has an idempotent other than `0` and `1`. -/
theorem not_connectedSpace_of_idempotent {B : Type*} [CommRing B] (e : B)
    (he : IsIdempotentElem e) (h0 : e ≠ 0) (h1 : e ≠ 1) : ¬ ConnectedSpace (PrimeSpectrum B) := by
  intro hc
  have hcl : IsClopen (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum B)) := by
    rw [← PrimeSpectrum.coe_isIdempotentElemEquivClopens_apply ⟨e, he⟩]
    exact (PrimeSpectrum.isIdempotentElemEquivClopens ⟨e, he⟩).isClopen
  rcases isClopen_iff.mp hcl with h | h
  · exact h0 (PrimeSpectrum.basicOpen_injOn_isIdempotentElem he IsIdempotentElem.zero
      (SetLike.ext' (h.trans (by simp))))
  · exact h1 (PrimeSpectrum.basicOpen_injOn_isIdempotentElem he IsIdempotentElem.one
      (SetLike.ext' (h.trans (by simp))))

/-- The punctured disc `X•_v = Spec F_v` of a field `k_v` is a single point (the generic point).
Catalogue: nt-not-formal-disc-punctured-formal-disc-of-a-local-field. -/
theorem subsingleton_puncturedFormalDisc (K : Type) [Field K] :
    Subsingleton (puncturedFormalDisc K) :=
  inferInstanceAs (Subsingleton (PrimeSpectrum (LaurentSeries K)))

/-- `X̄_v` splits when the place splits: for `k_v = ℚ × ℚ` over `k = k̄ = ℚ` (two embeddings),
`X̄_v` is disconnected (`Ō_v ≠ k̄[[ϖ]]`).
Catalogue: nt-not-formal-disc-punctured-formal-disc-of-a-local-field. -/
theorem not_connectedSpace_geometricFormalDisc :
    ¬ ConnectedSpace (geometricFormalDisc (ℚ × ℚ) ℚ ℚ) := by
  let e₀ : (ℚ × ℚ) ⊗[ℚ] ℚ := ((1, 0) : ℚ × ℚ) ⊗ₜ (1 : ℚ)
  have he₀ : IsIdempotentElem e₀ := by
    simp only [IsIdempotentElem, e₀, Algebra.TensorProduct.tmul_mul_tmul, Prod.mk_mul_mk, mul_one,
      mul_zero]
  let f₁ := Algebra.TensorProduct.productMap (AlgHom.fst ℚ ℚ ℚ) (AlgHom.id ℚ ℚ)
  let f₂ := Algebra.TensorProduct.productMap (AlgHom.snd ℚ ℚ ℚ) (AlgHom.id ℚ ℚ)
  have h₁ : f₁ e₀ = 1 := by simp [f₁, e₀, Algebra.TensorProduct.productMap_apply_tmul]
  have h₂ : f₂ e₀ = 0 := by simp [f₂, e₀, Algebra.TensorProduct.productMap_apply_tmul]
  refine not_connectedSpace_of_idempotent (PowerSeries.C e₀) (he₀.map PowerSeries.C) ?_ ?_
  · intro h
    have := congrArg (fun p => f₁ (PowerSeries.constantCoeff p)) h
    simp only [PowerSeries.constantCoeff_C, map_zero, h₁] at this
    exact one_ne_zero this
  · intro h
    have := congrArg (fun p => f₂ (PowerSeries.constantCoeff p)) h
    simp only [PowerSeries.constantCoeff_C, map_one, h₂] at this
    exact zero_ne_one this

section Pullback

variable {k : Type u} [CommRing k] (G : CommAlgCat.{u} k ⥤ GrpCat.{u})
  {c : CommAlgCat.{u} k ⥤ Type u} (ε : c ⟶ lieAlgebraFunctor G ⋙ forget GrpCat)
  {O : CommAlgCat.{u} k} (a : c.obj O)

/-- The inclusion `J_a(S) = Z_{G(S)}(ε(c(f)(a))) ⊆ G(S)` over an `O`-algebra `(S, f)`. -/
def regularCentralizerPullbackSubtype (p : (coyoneda.obj (op O)).Elements) :
    (regularCentralizerPullback G ε a).obj p →* G.obj p.1 :=
  (lieCentralizer G (ε.app p.1 (c.map p.2 a))).subtype

/-- Torus case: if every `G(S)` is commutative, `J_a(S) = G(S)` for every `O`-algebra `S`.
Catalogue: nt-con-pullback-of-the-regular-centralizer-along-a. -/
theorem surjective_regularCentralizerPullbackSubtype_of_commute
    (hG : ∀ S : CommAlgCat.{u} k, ∀ g h : G.obj S, Commute g h)
    (p : (coyoneda.obj (op O)).Elements) :
    Function.Surjective (regularCentralizerPullbackSubtype G ε a p) := fun g =>
  ⟨⟨g, Subgroup.mem_comap.mpr (Subgroup.mem_centralizer_singleton_iff.mpr (hG _ _ _).eq)⟩, rfl⟩

open MonoidalCategory in
/-- Degenerate point: where `ε(c(f)(a))` is the unit of `𝔤(S)` (`0 ∈ 𝔤`, written
multiplicatively), `J_a(S) = Z_G(0) = G(S)`.
Catalogue: nt-con-pullback-of-the-regular-centralizer-along-a. -/
theorem surjective_regularCentralizerPullbackSubtype_of_eq_one
    (p : (coyoneda.obj (op O)).Elements) (h : ε.app p.1 (c.map p.2 a) = 1) :
    Function.Surjective (regularCentralizerPullbackSubtype G ε a p) := by
  have h' : ((show lieAlgebraPoints G p.1 from ε.app p.1 (c.map p.2 a)) :
      G.obj (CommAlgCat.of k (DualNumber k) ⊗ p.1)) = 1 := congrArg Subtype.val h
  refine fun g =>
    ⟨⟨g, Subgroup.mem_comap.mpr (Subgroup.mem_centralizer_singleton_iff.mpr ?_)⟩, rfl⟩
  erw [h']
  exact (mul_one _).trans (one_mul _).symm

end Pullback

section PullbackProper

open Matrix

/-- `GL₂ : R ↦ GL₂(R)` as a group functor on `ℚ`-algebras. -/
def gl2 : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} where
  obj R := GrpCat.of (GL (Fin 2) R)
  map f := GrpCat.ofHom (Units.map
    (f.hom.toRingHom.mapMatrix : Matrix (Fin 2) (Fin 2) _ →+* _).toMonoidHom)
  map_id _ := GrpCat.hom_ext (MonoidHom.ext fun _ => Units.ext (Matrix.ext fun _ _ => rfl))
  map_comp _ _ := GrpCat.hom_ext (MonoidHom.ext fun _ => Units.ext (Matrix.ext fun _ _ => rfl))

/-- The point `(ℚ, id)` of `Spec ℚ` over itself. -/
abbrev basePt : (coyoneda.obj (op (CommAlgCat.of ℚ ℚ))).Elements :=
  ⟨CommAlgCat.of ℚ ℚ, 𝟙 _⟩

/-- `ε ⊗ 1 ∈ ℚ[ε] ⊗_ℚ ℚ`. -/
abbrev epsTmul : DualNumber ℚ ⊗[ℚ] ℚ := DualNumber.eps ⊗ₜ 1

/-- `1 + ε·E₁₂ ∈ GL₂(ℚ[ε] ⊗_ℚ ℚ)`. -/
def unipotentEps : GL (Fin 2) (DualNumber ℚ ⊗[ℚ] ℚ) where
  val := !![1, epsTmul; 0, 1]
  inv := !![1, -epsTmul; 0, 1]
  val_inv := by simp [Matrix.one_fin_two]
  inv_val := by simp [Matrix.one_fin_two]

/-- `diag(1, 2) ∈ GL₂(ℚ)`. -/
def diagOneTwo : GL (Fin 2) ℚ where
  val := !![1, 0; 0, 2]
  inv := !![1, 0; 0, 1 / 2]
  val_inv := by simp [Matrix.one_fin_two]
  inv_val := by simp [Matrix.one_fin_two]

/-- `1 + ε·E₁₂ ∈ 𝔤𝔩₂(ℚ) = ker(GL₂(ℚ[ε]) → GL₂(ℚ))`. -/
def unipotentEpsLie : (lieAlgebraFunctor gl2 ⋙ forget GrpCat).obj (CommAlgCat.of ℚ ℚ) :=
  ⟨unipotentEps, MonoidHom.mem_ker.mpr (Units.ext (Matrix.ext fun i j => by
    change Algebra.TensorProduct.lid ℚ ℚ (Algebra.TensorProduct.map (TrivSqZeroExt.fstHom ℚ ℚ ℚ)
      (AlgHom.id ℚ ℚ) (!![1, epsTmul; 0, 1] i j)) = (1 : Matrix (Fin 2) (Fin 2) ℚ) i j
    fin_cases i <;> fin_cases j <;> simp [epsTmul]))⟩

/-- `J_a` can be proper: for `G = GL₂`, `c = 𝔤𝔩₂`, `ε = id` and `a = 1 + ε·E₁₂ ∈ 𝔤𝔩₂(ℚ)`, the
inclusion `J_a(ℚ) = Z_{GL₂(ℚ)}(a) ⊆ GL₂(ℚ)` misses `diag(1, 2)`, which does not commute with `a`.
Catalogue: nt-con-pullback-of-the-regular-centralizer-along-a. -/
theorem exists_not_surjective_regularCentralizerPullbackSubtype_gl2 :
    ∃ a : (lieAlgebraFunctor gl2 ⋙ forget GrpCat).obj (CommAlgCat.of ℚ ℚ),
      ¬ Function.Surjective (regularCentralizerPullbackSubtype gl2 (𝟙 _) a basePt) := by
  refine ⟨unipotentEpsLie, fun hs => ?_⟩
  obtain ⟨j, hj⟩ := hs diagOneTwo
  have hm := j.2
  change j.1 ∈ lieCentralizer gl2
    ((lieAlgebraFunctor gl2 ⋙ forget GrpCat).map (𝟙 _) unipotentEpsLie) at hm
  have e : (lieAlgebraFunctor gl2 ⋙ forget GrpCat).map (𝟙 _) unipotentEpsLie =
      unipotentEpsLie := by
    simp
  rw [e] at hm
  have hc := Subgroup.mem_centralizer_singleton_iff.mp (Subgroup.mem_comap.mp hm)
  have hj' : (j.1 : GL (Fin 2) ℚ) = diagOneTwo := hj
  have h01 := congrArg (fun u : GL (Fin 2) (DualNumber ℚ ⊗[ℚ] ℚ) =>
    (u : Matrix (Fin 2) (Fin 2) (DualNumber ℚ ⊗[ℚ] ℚ)) 0 1) hc
  change ((Matrix.map (Units.val (α := Matrix (Fin 2) (Fin 2) ℚ) j.1) fun q =>
      Algebra.TensorProduct.map (TrivSqZeroExt.inlAlgHom ℚ ℚ ℚ) (AlgHom.id ℚ ℚ)
        ((Algebra.TensorProduct.lid ℚ ℚ).symm q)) * !![1, epsTmul; 0, 1]) 0 1 =
    (!![1, epsTmul; 0, 1] * Matrix.map (Units.val (α := Matrix (Fin 2) (Fin 2) ℚ) j.1) fun q =>
      Algebra.TensorProduct.map (TrivSqZeroExt.inlAlgHom ℚ ℚ ℚ) (AlgHom.id ℚ ℚ)
        ((Algebra.TensorProduct.lid ℚ ℚ).symm q)) 0 1 at h01
  rw [hj'] at h01
  simp [diagOneTwo, epsTmul, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have h := congrArg (fun z => TrivSqZeroExt.snd (Algebra.TensorProduct.rid ℚ ℚ _ z)) h01
  norm_num at h

end PullbackProper

section Cameral

variable {kv : Type u} [CommRing kv] {c t : Scheme.{u}} (π : t ⟶ c) (a : formalDisc kv ⟶ c)

/-- The projection `X̃_{a,v} → t` is `W`-equivariant: `pr_t ∘ w = ρ(w) ∘ pr_t`.
Catalogue: nt-con-cameral-cover. -/
theorem weylAct_snd {W : Type*} [Monoid W] (ρ : W →* End t) (hρ : ∀ w, (ρ w : t ⟶ t) ≫ π = π)
    (w : W) : (Scheme.localCameralCover.weylAct π a ρ hρ w).left ≫ pullback.snd a π =
      pullback.snd a π ≫ (ρ w : t ⟶ t) :=
  pullback.lift_snd _ _ _

/-- If `t` is empty, so is `X̃_{a,v}`: the cover is the base change of `t`, not `X_v` itself.
Catalogue: nt-con-cameral-cover. -/
theorem isEmpty_localCameralCover [IsEmpty t] : IsEmpty (Scheme.localCameralCover π a).left :=
  ⟨fun x => IsEmpty.elim ‹IsEmpty t› ((pullback.snd a π).base x)⟩

end Cameral

section Normalization

variable (O C A : Type u) [CommRing O] [CommRing C] [CommRing A] [Algebra C O] [Algebra C A]

/-- The normalisation is normal: an element of the total ring of fractions integral over the
normalisation already lies in it.
Catalogue: nt-con-normalization-of-the-cameral-cover. -/
theorem exists_normalizedCameralRing_of_isIntegral_normalizedCameralRing
    (y : FractionRing (O ⊗[C] A)) (hy : IsIntegral (normalizedCameralRing O C A) y) :
    ∃ z : normalizedCameralRing O C A, (z : FractionRing (O ⊗[C] A)) = y :=
  ⟨⟨y, isIntegral_trans y hy⟩, rfl⟩

/-- Normalisation is birational: `Ō ⊗_C A` embeds in its normalisation.
Catalogue: nt-con-normalization-of-the-cameral-cover. -/
theorem injective_algebraMap_normalizedCameralRing :
    Function.Injective (algebraMap (O ⊗[C] A) (normalizedCameralRing O C A)) := fun _ _ h =>
  IsFractionRing.injective (O ⊗[C] A) (FractionRing (O ⊗[C] A)) (congrArg Subtype.val h)

/-- If `Ō ⊗_C A` is already a normal domain, it is its own normalisation.
Catalogue: nt-con-normalization-of-the-cameral-cover. -/
theorem surjective_algebraMap_normalizedCameralRing [IsDomain (O ⊗[C] A)]
    [IsIntegrallyClosed (O ⊗[C] A)] :
    Function.Surjective (algebraMap (O ⊗[C] A) (normalizedCameralRing O C A)) := by
  rintro ⟨y, hy⟩
  obtain ⟨b, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hy
  exact ⟨b, rfl⟩

variable {O C A} {W : Type*} [Monoid W] (ρ : W →* (A ≃ₐ[C] A))

/-- `id_Ō ⊗ ρ(w)` on `Ō ⊗_C A`. -/
abbrev tensorWeyl (w : W) : O ⊗[C] A →+* O ⊗[C] A :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl (R := C) (A₁ := O)) (ρ w)).toRingEquiv.toRingHom

/-- The extension of `id_Ō ⊗ ρ(w)` to the total ring of fractions. -/
abbrev fractionWeyl (w : W) : FractionRing (O ⊗[C] A) →+* FractionRing (O ⊗[C] A) :=
  IsLocalization.map (M := nonZeroDivisors (O ⊗[C] A)) (T := nonZeroDivisors (O ⊗[C] A))
    (S := FractionRing (O ⊗[C] A)) (FractionRing (O ⊗[C] A)) (tensorWeyl ρ w)
    (Submonoid.map_le_iff_le_comap.mp (MulEquivClass.map_nonZeroDivisors
      (Algebra.TensorProduct.congr (AlgEquiv.refl (R := C) (A₁ := O)) (ρ w))).le)

/-- `weylAct ρ w` is `fractionWeyl ρ w` on the underlying fractions. -/
theorem coe_weylAct (w : W) (y : normalizedCameralRing O C A) :
    (normalizedCameralRing.weylAct ρ w y : FractionRing (O ⊗[C] A)) = fractionWeyl ρ w y :=
  rfl

/-- `fractionWeyl ρ w` extends `id_Ō ⊗ ρ(w)`. -/
theorem fractionWeyl_algebraMap (w : W) (b : O ⊗[C] A) :
    fractionWeyl ρ w (algebraMap (O ⊗[C] A) (FractionRing (O ⊗[C] A)) b) =
      algebraMap (O ⊗[C] A) (FractionRing (O ⊗[C] A)) (tensorWeyl ρ w b) :=
  IsLocalization.map_eq _ _

/-- `id_Ō ⊗ ρ(1)` is the identity. -/
theorem tensorWeyl_one (b : O ⊗[C] A) : tensorWeyl (O := O) ρ 1 b = b := by
  induction b using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- `id_Ō ⊗ ρ(w w') = (id_Ō ⊗ ρ(w)) ∘ (id_Ō ⊗ ρ(w'))`. -/
theorem tensorWeyl_mul (w w' : W) (b : O ⊗[C] A) :
    tensorWeyl (O := O) ρ (w * w') b = tensorWeyl ρ w (tensorWeyl ρ w' b) := by
  induction b using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [AlgEquiv.mul_apply]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The `W`-action on the normalisation extends `id_Ō ⊗ ρ(w)` on `Ō ⊗_C A`: the normalisation map
`Ō ⊗_C A → X̃‾` is `W`-equivariant.
Catalogue: nt-con-normalization-of-the-cameral-cover. -/
theorem weylAct_algebraMap (w : W) (b : O ⊗[C] A) :
    normalizedCameralRing.weylAct ρ w (algebraMap (O ⊗[C] A) (normalizedCameralRing O C A) b) =
      algebraMap (O ⊗[C] A) (normalizedCameralRing O C A)
        (Algebra.TensorProduct.congr (AlgEquiv.refl (R := C) (A₁ := O)) (ρ w) b) :=
  Subtype.ext ((coe_weylAct ρ w _).trans (fractionWeyl_algebraMap ρ w b))

/-- Action law: `1 ∈ W` acts trivially on the normalisation.
Catalogue: nt-con-normalization-of-the-cameral-cover. -/
theorem weylAct_one : normalizedCameralRing.weylAct (O := O) ρ 1 = RingHom.id _ := by
  have h : fractionWeyl (O := O) ρ 1 = RingHom.id (FractionRing (O ⊗[C] A)) :=
    IsLocalization.ringHom_ext (nonZeroDivisors (O ⊗[C] A)) (RingHom.ext fun b => by
      rw [RingHom.comp_apply, fractionWeyl_algebraMap, tensorWeyl_one]; rfl)
  ext y : 2
  rw [coe_weylAct, h]
  rfl

/-- Action law: `w w'` acts as `w` after `w'`.
Catalogue: nt-con-normalization-of-the-cameral-cover. -/
theorem weylAct_mul (w w' : W) :
    normalizedCameralRing.weylAct (O := O) ρ (w * w') =
      (normalizedCameralRing.weylAct ρ w).comp (normalizedCameralRing.weylAct ρ w') := by
  have h : fractionWeyl (O := O) ρ (w * w') = (fractionWeyl ρ w).comp (fractionWeyl ρ w') :=
    IsLocalization.ringHom_ext (nonZeroDivisors (O ⊗[C] A)) (RingHom.ext fun b => by
      simp only [RingHom.comp_apply, fractionWeyl_algebraMap, tensorWeyl_mul])
  ext y : 2
  rw [RingHom.comp_apply, coe_weylAct, coe_weylAct, coe_weylAct, h]
  rfl

/-- On schemes, the normalisation `X̃‾_{a,v̄} → X̃_{a,v̄} = Spec (Ō ⊗_C A)` intertwines the action
of `w` on `X̃‾_{a,v̄}` with `id ×_c ρ(w)` on `X̃_{a,v̄}`.
Catalogue: nt-con-normalization-of-the-cameral-cover. -/
theorem normalizedCameralCover_weylAct_comp (w : W) :
    (normalizedCameralCover.weylAct (O := O) ρ w).left ≫
        Spec.map (CommRingCat.ofHom (algebraMap (O ⊗[C] A) (normalizedCameralRing O C A))) =
      Spec.map (CommRingCat.ofHom (algebraMap (O ⊗[C] A) (normalizedCameralRing O C A))) ≫
        Spec.map (CommRingCat.ofHom (tensorWeyl ρ w)) := by
  change Spec.map (CommRingCat.ofHom (normalizedCameralRing.weylAct ρ w)) ≫ _ = _
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 2
  exact RingHom.ext fun b => weylAct_algebraMap ρ w b

end Normalization

section Monodromy

/-- The sign representation of `ℤˣ = {±1}` on `ℚ` (`W = S₂` on `t` for `SL₂`). -/
def signRep : Representation ℚ ℤˣ ℚ where
  toFun u := ((u : ℤ) : ℚ) • LinearMap.id
  map_one' := by ext; simp
  map_mul' u v := by ext; simp [mul_comm]

/-- Trivial (unramified) monodromy has defect `0`.
Catalogue: nt-con-monodromy-homomorphism-and-defect-of-a-chevalley-base-point. -/
theorem monodromyDefect_one {K V Γ W : Type*} [Field K] [AddCommGroup V] [Module K V] [Group Γ]
    [Group W] (ρt : Representation K W V) : monodromyDefect ρt (1 : Γ →* W) = 0 := by
  have h : Representation.invariants (MonoidHom.comp ρt (1 : Γ →* W)) = ⊤ := by
    ext v
    simp [Representation.mem_invariants]
  rw [monodromyDefect, h, finrank_top, Nat.sub_self]

/-- Monodromy onto `W = {±1}` acting by `-1` on `t = ℚ` (the `SL₂` case `a = ϖ`) has defect
`dim t = 1`.
Catalogue: nt-con-monodromy-homomorphism-and-defect-of-a-chevalley-base-point. -/
theorem monodromyDefect_signRep : monodromyDefect signRep (MonoidHom.id ℤˣ) = 1 := by
  have h : Representation.invariants (MonoidHom.comp signRep (MonoidHom.id ℤˣ)) = ⊥ := by
    ext v
    simp only [Representation.mem_invariants, Submodule.mem_bot]
    constructor
    · intro hv
      have := hv (-1)
      simp [signRep] at this
      linarith
    · rintro rfl g
      simp
  rw [monodromyDefect, h, finrank_bot, Module.finrank_self]

/-- When `W` acts freely on the geometric points over `x`, `π_a•(σ) = 1` iff `σ` fixes `x`.
Catalogue: nt-con-monodromy-homomorphism-and-defect-of-a-chevalley-base-point. -/
theorem CameralMonodromy.hom_eq_one_iff {F L W : Type*} [Field F] [CommRing L] [Algebra F L]
    [Group W] {ρ : W →* (L ≃ₐ[F] L)} {x : L →ₐ[F] AlgebraicClosure F}
    (φ : CameralMonodromy ρ x) (hfree : ∀ w, x.comp (ρ w).toAlgHom = x → w = 1)
    (σ : Field.absoluteGaloisGroup F) :
    φ.hom σ = 1 ↔ (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F).toAlgHom.comp x = x := by
  rw [φ.galois_comp σ]
  refine ⟨fun h => ?_, hfree _⟩
  rw [h, map_one]
  ext
  rfl

end Monodromy

section Springer

variable (k : Type*) [CommRing k] (H : Type*) [CommRing H] [HopfAlgebra k H]
  (R : Type*) [CommRing R] [Algebra k R] (γ : lieAlgebra k H (LaurentSeries R))

/-- A centralizer element `j` moves the base point `[1]` of the fibre at an integral `γ` to
`[j]`. -/
theorem smul_basePoint
    (h : (QuotientGroup.mk 1 : AffineGrassmannian k H R) ∈ affineSpringerFiber k H R γ)
    (j : loopCentralizer k H R γ) :
    ((j • (⟨QuotientGroup.mk 1, h⟩ : affineSpringerFiber k H R γ) :
      affineSpringerFiber k H R γ) : AffineGrassmannian k H R) =
      QuotientGroup.mk (j : LoopGroup k H R) := by
  show (j : LoopGroup k H R) • (QuotientGroup.mk 1 : AffineGrassmannian k H R) = _
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]

/-- An arc point of the centralizer fixes the base point. -/
theorem arc_smul_basePoint
    (h : (QuotientGroup.mk 1 : AffineGrassmannian k H R) ∈ affineSpringerFiber k H R γ)
    (j : arcCentralizer k H R γ) :
    (((⟨ArcGroup.toLoopGroup k H R j.1, j.2⟩ : loopCentralizer k H R γ) •
      (⟨QuotientGroup.mk 1, h⟩ : affineSpringerFiber k H R γ) : affineSpringerFiber k H R γ) :
      AffineGrassmannian k H R) = QuotientGroup.mk 1 := by
  show ArcGroup.toLoopGroup k H R j.1 • (QuotientGroup.mk 1 : AffineGrassmannian k H R) = _
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
  exact QuotientGroup.eq.mpr ⟨j.1⁻¹, by rw [map_inv, mul_one]⟩

end Springer

section Symmetry

variable {k : Type u} [CommRing k] (G : CommAlgCat.{u} k ⥤ GrpCat.{u})
  {c : CommAlgCat.{u} k ⥤ Type u} (ε : c ⟶ lieAlgebraFunctor G ⋙ forget GrpCat)
  (R : Type u) [CommRing R] [Algebra k R] (a : c.obj (CommAlgCat.of k (PowerSeries k)))

/-- A point `j ∈ J_a(R((ϖ)))` has trivial class in `P_v(J_a)` iff it extends over the disc,
`j ∈ J_a(R[[ϖ]])`.
Catalogue: nt-def-symmetry-group-of-an-affine-springer-fiber. -/
theorem symmetryGroup_mk_eq_one_iff (j : (regularCentralizerPullback G ε a).obj (loopElement R)) :
    (QuotientGroup.mk j : symmetryGroup G ε R a) = QuotientGroup.mk 1 ↔
      j ∈ ((regularCentralizerPullback G ε a).map (arcToLoop R)).hom.range := by
  rw [QuotientGroup.eq, mul_one, inv_mem_iff]

/-- Classes are left cosets `j·J_a(R[[ϖ]])`.
Catalogue: nt-def-symmetry-group-of-an-affine-springer-fiber. -/
theorem symmetryGroup_mk_mul (j u : (regularCentralizerPullback G ε a).obj (loopElement R))
    (hu : u ∈ ((regularCentralizerPullback G ε a).map (arcToLoop R)).hom.range) :
    (QuotientGroup.mk (j * u) : symmetryGroup G ε R a) = QuotientGroup.mk j :=
  QuotientGroup.eq.mpr (by rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]; exact inv_mem hu)

/-- Degenerate group: if every `G(S)` is trivial, so is `J_a(R((ϖ)))`, hence `P_v(J_a)(R)`.
Catalogue: nt-def-symmetry-group-of-an-affine-springer-fiber. -/
theorem subsingleton_symmetryGroup_of_subsingleton [∀ S, Subsingleton (G.obj S)] :
    Subsingleton (symmetryGroup G ε R a) := by
  refine ⟨fun x y => ?_⟩
  induction x using QuotientGroup.induction_on
  induction y using QuotientGroup.induction_on
  exact congrArg _ (Subtype.ext (Subsingleton.elim _ _))

/-- Degenerate ring: over the zero ring `R`, `R[[ϖ]] → R((ϖ))` is an isomorphism of
`O_v`-algebras, so every loop of `J_a` extends over the disc and `P_v(J_a)(R)` is trivial.
Catalogue: nt-def-symmetry-group-of-an-affine-springer-fiber. -/
theorem subsingleton_symmetryGroup_of_subsingleton_ring [Subsingleton R] :
    Subsingleton (symmetryGroup G ε R a) := by
  let f : LaurentSeries R →ₐ[k] PowerSeries R :=
    { toFun := 0
      map_one' := Subsingleton.elim _ _
      map_mul' := fun _ _ => Subsingleton.elim _ _
      map_zero' := rfl
      map_add' := fun _ _ => Subsingleton.elim _ _
      commutes' := fun _ => Subsingleton.elim _ _ }
  let i : loopElement (k := k) R ⟶ arcElement R :=
    ⟨CommAlgCat.ofHom f, CommAlgCat.hom_ext (AlgHom.ext fun _ =>
      Subsingleton.elim (α := PowerSeries R) _ _)⟩
  have hi : i ≫ arcToLoop R = 𝟙 _ :=
    CategoryOfElements.ext _ _ _ (CommAlgCat.hom_ext (AlgHom.ext fun _ =>
      Subsingleton.elim (α := LaurentSeries R) _ _))
  have hs : Function.Surjective ((regularCentralizerPullback G ε a).map (arcToLoop R)).hom :=
    fun j => ⟨((regularCentralizerPullback G ε a).map i).hom j, by
      rw [← GrpCat.comp_apply, ← Functor.map_comp, hi, CategoryTheory.Functor.map_id]
      rfl⟩
  refine ⟨fun x y => ?_⟩
  induction x using QuotientGroup.induction_on
  induction y using QuotientGroup.induction_on
  rename_i x y
  obtain ⟨h, hh⟩ := hs (x⁻¹ * y)
  exact QuotientGroup.eq.mpr ⟨h, hh⟩

end Symmetry

end AffineSpringerLocalSanity
