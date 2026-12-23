import Canon.RepresentationTheory.FiniteReductive.HarishChandraSeries
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.Trace

noncomputable section

open CategoryTheory SemidirectProduct

namespace RT.Witnesses.RepresentationTheory.FiniteReductive.HarishChandraSeries

section Regular

variable {W : Type} [Group W]

/-- Left translation `δ_w ↦ δ_{vw}` on `A[W]`. -/
def leftMul (A : Type) [CommRing A] : W →* Module.End A (W →₀ A) where
  toFun v := Finsupp.lmapDomain A A (v * ·)
  map_one' := by ext; simp
  map_mul' v w := by ext; simp [mul_assoc]

theorem leftMul_single {A : Type} [CommRing A] (v w : W) (r : A) :
    leftMul A v (Finsupp.single w r) = Finsupp.single (v * w) r := by
  simp [leftMul]

theorem leftMul_apply {A : Type} [CommRing A] (v : W) (F : W →₀ A) (w : W) :
    leftMul A v F w = F (v⁻¹ * w) := by
  have h := Finsupp.mapDomain_apply (mul_right_injective v) F (v⁻¹ * w)
  rwa [mul_inv_cancel_left] at h

/-- Right translation `δ_w ↦ δ_{wg⁻¹}`: the action of `G = W` on `k[G]`. -/
def rightRep (k : Type) [Field k] : Representation k W (W →₀ k) where
  toFun g := Finsupp.lmapDomain k k (· * g⁻¹)
  map_one' := by ext; simp
  map_mul' g h := by ext; simp [mul_assoc]

theorem rightRep_single {k : Type} [Field k] (g w : W) (r : k) :
    rightRep k g (Finsupp.single w r) = Finsupp.single (w * g⁻¹) r := by
  simp [rightRep]

theorem rightRep_apply {k : Type} [Field k] (g : W) (F : W →₀ k) (w : W) :
    rightRep k g F w = F (w * g) := by
  have h := Finsupp.mapDomain_apply (mul_left_injective g⁻¹) F (w * g)
  rwa [mul_inv_cancel_right] at h

theorem rightRep_mul_leftMul {k : Type} [Field k] (g v : W) :
    rightRep k g * leftMul k v = leftMul k v * rightRep k g := by
  ext w : 2
  simp [leftMul_single, rightRep_single, mul_assoc]

variable (k : Type) [Field k]

/-- `k[G]` with `G` acting by right translation: `R^G_1(1)`. -/
abbrev regularRep [Finite W] : FDRep k W := FDRep.of (rightRep k (W := W))

variable {k}

/-- A `G`-equivariant linear map as a morphism of `FDRep`. -/
def homOfComm {X Y : FDRep k W} (l : X →ₗ[k] Y) (h : ∀ g, l ∘ₗ X.ρ g = Y.ρ g ∘ₗ l) : X ⟶ Y :=
  ⟨⟨ModuleCat.ofHom l⟩, fun g ↦ by
    ext x
    exact LinearMap.congr_fun (h g) x⟩

theorem hom_comm_apply {X Y : FDRep k W} (ψ : X ⟶ Y) (g : W) (x : X) :
    ψ.hom.hom.hom (X.ρ g x) = Y.ρ g (ψ.hom.hom.hom x) :=
  ConcreteCategory.congr_hom ((forget (FGModuleCat k)).congr_map (ψ.comm g)) x

/-- The left translations commuting with `G`, as a subalgebra. -/
abbrev commutant : Subalgebra k (Module.End k (W →₀ k)) :=
  Subalgebra.centralizer k (Set.range (rightRep k (W := W)))

theorem leftMul_mem_commutant (v : W) : leftMul k v ∈ commutant (k := k) := by
  rintro _ ⟨g, rfl⟩
  exact rightRep_mul_leftMul g v

/-- `E ↦ E` from the commutant to `End_G(k[G])`. -/
def commutantHom [Finite W] : commutant (k := k) (W := W) →+* End (regularRep k (W := W)) where
  toFun E := homOfComm (X := regularRep k) (Y := regularRep k) E.1 fun g ↦
    (E.2 _ ⟨g, rfl⟩).symm
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem commutant_apply_single (E : commutant (k := k) (W := W)) (w : W) (r : k) :
    E.1 (Finsupp.single w r) = r • rightRep k w⁻¹ (E.1 (Finsupp.single 1 1)) := by
  have h := LinearMap.congr_fun (E.2 _ ⟨w⁻¹, rfl⟩) (Finsupp.single 1 r)
  simp only [Module.End.mul_apply, rightRep_single, inv_inv, one_mul] at h
  rw [← h, ← map_smul, ← map_smul, Finsupp.smul_single_one]

/-- `E ↦ E(δ_1) = Σ c_v δ_v ↦ Σ c_v η(v)`. -/
def evalRep (η : FDRep k W) : (W →₀ k) →ₗ[k] Module.End k η :=
  Finsupp.linearCombination k fun w ↦ η.ρ w

theorem evalRep_single (η : FDRep k W) (w : W) (r : k) :
    evalRep η (Finsupp.single w r) = r • η.ρ w :=
  Finsupp.linearCombination_single _ _ _

theorem evalRep_rightRep (η : FDRep k W) (g : W) (a : W →₀ k) :
    evalRep η (rightRep k g a) = evalRep η a * η.ρ g⁻¹ := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, add_mul]
  | single w r => rw [rightRep_single, evalRep_single, evalRep_single, map_mul, smul_mul_assoc]

theorem evalRep_commutant (η : FDRep k W) (E : commutant (k := k) (W := W)) (b : W →₀ k) :
    evalRep η (E.1 b) = evalRep η (E.1 (Finsupp.single 1 1)) * evalRep η b := by
  induction b using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, mul_add]
  | single w r =>
    rw [commutant_apply_single, map_smul, evalRep_rightRep, evalRep_single, inv_inv,
      mul_smul_comm]

/-- The representation `E ↦ Σ_v E(δ_1)_v η(v)` of the commutant on `η`. -/
def commutantRep (η : FDRep k W) : commutant (k := k) (W := W) →ₐ[k] Module.End k η where
  toFun E := evalRep η (E.1 (Finsupp.single 1 1))
  map_one' := by
    change evalRep η (Finsupp.single 1 1) = 1
    rw [evalRep_single, map_one, one_smul]
  map_mul' E F := by
    change evalRep η (E.1 (F.1 (Finsupp.single 1 1))) = _
    rw [evalRep_commutant]
  map_zero' := by
    change evalRep η 0 = 0
    exact map_zero _
  map_add' E F := by
    change evalRep η (E.1 _ + F.1 _) = _
    exact map_add _ _ _
  commutes' r := by
    change evalRep η ((algebraMap k (Module.End k (W →₀ k)) r) (Finsupp.single 1 1)) = _
    rw [Module.algebraMap_end_apply, map_smul, evalRep_single, map_one, one_smul,
      Algebra.algebraMap_eq_smul_one]

/-- `λ ↦ (x ↦ Σ_w λ(η(w) x) δ_w)`, the inverse of `ψ ↦ δ_1^* ∘ ψ`. -/
def dualLift (η : FDRep k W) [Finite W] (l : Module.Dual k η) : η →ₗ[k] (W →₀ k) :=
  (Finsupp.linearEquivFunOnFinite k k W).symm.toLinearMap ∘ₗ LinearMap.pi fun w ↦ l ∘ₗ η.ρ w

theorem dualLift_apply (η : FDRep k W) [Finite W] (l : Module.Dual k η) (x : η) (w : W) :
    dualLift η l x w = l (η.ρ w x) := rfl

theorem dualLift_comm (η : FDRep k W) [Finite W] (l : Module.Dual k η) (g : W) :
    dualLift η l ∘ₗ η.ρ g = (regularRep k).ρ g ∘ₗ dualLift η l := by
  refine LinearMap.ext fun x ↦ Finsupp.ext fun w ↦ ?_
  change dualLift η l (η.ρ g x) w = rightRep k g (dualLift η l x) w
  rw [rightRep_apply, dualLift_apply, dualLift_apply, map_mul, Module.End.mul_apply]

/-- The multiplicity space of `η` in `k[G]`: `Hom_G(η, k[G]) ≃ η^*`, `ψ ↦ δ_1^* ∘ ψ`. -/
def homDualEquiv (η : FDRep k W) [Finite W] : (η ⟶ regularRep k) ≃ₗ[k] Module.Dual k η where
  toFun ψ := Finsupp.lapply 1 ∘ₗ ψ.hom.hom.hom
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun l := homOfComm (dualLift η l) (dualLift_comm η l)
  left_inv ψ := by
    refine Action.Hom.ext (FGModuleCat.hom_ext (LinearMap.ext fun x ↦ Finsupp.ext fun w ↦ ?_))
    change (ψ.hom.hom.hom (η.ρ w x)) 1 = ψ.hom.hom.hom x w
    rw [hom_comm_apply]
    change rightRep k w (ψ.hom.hom.hom x) 1 = _
    rw [rightRep_apply, one_mul]
  right_inv l := by
    refine LinearMap.ext fun x ↦ ?_
    change l (η.ρ 1 x) = l x
    rw [map_one, Module.End.one_apply]

end Regular

section Coxeter

variable {B R C : Type} [Group R] [Group C] {M : CoxeterMatrix B} (cs : CoxeterSystem M R)
  (φ : C →* MulAut R)

theorem genericHeckeOperator_inl (A : Type) [CommRing A] (i : B) :
    cs.genericHeckeOperator φ A (fun _ ↦ 1) (.inl i) = leftMul A (inl (cs.simple i)) := by
  ext w : 2
  simp [CoxeterSystem.genericHeckeOperator, leftMul_single]

theorem genericHeckeOperator_inr (A : Type) [CommRing A] (x : C) :
    cs.genericHeckeOperator φ A (fun _ ↦ 1) (.inr x) = leftMul A (inr x) := by
  ext w : 2
  simp [CoxeterSystem.genericHeckeOperator, leftMul_single]

theorem leftMul_mem_genericHeckeAlgebra (A : Type) [CommRing A] (w : R ⋊[φ] C) :
    leftMul A w ∈ cs.genericHeckeAlgebra φ A (fun _ ↦ 1) := by
  rw [← inl_left_mul_inr_right w, map_mul]
  refine Subalgebra.mul_mem _ ?_
    (Algebra.subset_adjoin ⟨.inr w.right, genericHeckeOperator_inr cs φ A _⟩)
  refine cs.simple_induction
    (p := fun r ↦ leftMul A (inl r : R ⋊[φ] C) ∈ cs.genericHeckeAlgebra φ A (fun _ ↦ 1)) w.left
    (fun i ↦ Algebra.subset_adjoin ⟨.inl i, genericHeckeOperator_inl cs φ A i⟩) ?_ ?_
  · rw [map_one, map_one]
    exact Subalgebra.one_mem _
  · intro a b ha hb
    rw [map_mul, map_mul]
    exact Subalgebra.mul_mem _ ha hb

variable (k : Type) [Field k]

theorem genericHeckeAlgebra_le_commutant :
    cs.genericHeckeAlgebra φ k (fun _ ↦ 1) ≤ commutant (k := k) := by
  refine Algebra.adjoin_le ?_
  rintro _ ⟨x | x, rfl⟩
  · rw [genericHeckeOperator_inl]
    exact leftMul_mem_commutant _
  · rw [genericHeckeOperator_inr]
    exact leftMul_mem_commutant _

/-- `a_w`: left translation by `w`. -/
def regularBasis (w : R ⋊[φ] C) : cs.genericHeckeAlgebra φ k (fun _ ↦ 1) :=
  ⟨leftMul k w, leftMul_mem_genericHeckeAlgebra cs φ k w⟩

variable [Finite (R ⋊[φ] C)]

/-- `H → H_f = End_G(k[G])`, `a ↦ a`. -/
def regularSpecialise :
    cs.genericHeckeAlgebra φ k (fun _ ↦ 1) →+* End (regularRep k (W := R ⋊[φ] C)) :=
  commutantHom.comp (Subalgebra.inclusion (genericHeckeAlgebra_le_commutant cs φ k)).toRingHom

/-- `T_w = a_w`, left translation by `w` on `k[G]`. -/
def regularT (w : R ⋊[φ] C) : regularRep k (W := R ⋊[φ] C) ⟶ regularRep k :=
  regularSpecialise cs φ k (regularBasis cs φ k w)

/-- `η'`: the representation `a_w ↦ η(w)` of `H`, as matrices in the basis `finBasis`. -/
def regularGenericRep (η : FDRep k (R ⋊[φ] C)) :
    cs.genericHeckeAlgebra φ k (fun _ ↦ 1) →ₐ[k]
      Matrix (Fin (Module.finrank k η)) (Fin (Module.finrank k η)) k :=
  (LinearMap.toMatrixAlgEquiv (Module.finBasis k η)).toAlgHom.comp
    ((commutantRep η).comp (Subalgebra.inclusion (genericHeckeAlgebra_le_commutant cs φ k)))

/-- `δ_1^*`-evaluation `End_G(k[G]) → k[G]`, `ψ ↦ ψ(δ_1)`. -/
def evalOne : End (regularRep k (W := R ⋊[φ] C)) →ₗ[k] (R ⋊[φ] C →₀ k) where
  toFun ψ := ψ.hom.hom.hom (Finsupp.single 1 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem evalOne_regularT (w : R ⋊[φ] C) :
    evalOne φ k (regularT cs φ k w) = Finsupp.single w 1 := by
  change leftMul k w (Finsupp.single 1 1) = _
  rw [leftMul_single, mul_one]

theorem evalOne_injective : Function.Injective (evalOne φ k) := by
  intro ψ ψ' h
  have key : ∀ (ψ : End (regularRep k (W := R ⋊[φ] C))) w r,
      ψ.hom.hom.hom (Finsupp.single w r) = r • rightRep k w⁻¹ (evalOne φ k ψ) := by
    intro ψ w r
    have := hom_comm_apply ψ w⁻¹ (Finsupp.single 1 r)
    change ψ.hom.hom.hom (rightRep k w⁻¹ (Finsupp.single 1 r)) =
      rightRep k w⁻¹ (ψ.hom.hom.hom (Finsupp.single 1 r)) at this
    rw [rightRep_single, inv_inv, one_mul] at this
    rw [this, ← Finsupp.smul_single_one, map_smul, map_smul]
    rfl
  exact Action.Hom.ext (FGModuleCat.hom_ext (Finsupp.lhom_ext fun w r ↦ by rw [key, key, h]))

theorem linearIndependent_regularT : LinearIndependent k (regularT cs φ k) := by
  refine LinearIndependent.of_comp (evalOne φ k) ?_
  rw [show ⇑(evalOne φ k) ∘ regularT cs φ k = fun w ↦ Finsupp.single w 1 from
    funext (evalOne_regularT cs φ k)]
  exact Finsupp.linearIndependent_single_one k (R ⋊[φ] C)

theorem span_regularT : Submodule.span k (Set.range (regularT cs φ k)) = ⊤ := by
  refine eq_top_iff.mpr fun ψ _ ↦ ?_
  have hψ : ψ = (evalOne φ k ψ).sum fun w r ↦ r • regularT cs φ k w := by
    refine evalOne_injective φ k ?_
    rw [map_finsuppSum]
    simp only [map_smul, evalOne_regularT, Finsupp.smul_single_one, Finsupp.sum_single]
  rw [hψ]
  exact Submodule.sum_mem _ fun w _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, rfl⟩)

theorem trace_rightComp_regularT (η : FDRep k (R ⋊[φ] C)) (v : R ⋊[φ] C) :
    LinearMap.trace k (η ⟶ regularRep k) (Linear.rightComp k η (regularT cs φ k v)) =
      η.character v⁻¹ := by
  rw [← LinearMap.trace_conj' _ (homDualEquiv η)]
  have : (homDualEquiv η).conj (Linear.rightComp k η (regularT cs φ k v)) =
      Module.Dual.transpose (R := k) (η.ρ v⁻¹) := by
    refine LinearMap.ext fun l ↦ LinearMap.ext fun x ↦ ?_
    rw [LinearEquiv.conj_apply, Module.Dual.transpose_apply]
    change leftMul k v (dualLift η l x) 1 = l (η.ρ v⁻¹ x)
    rw [leftMul_apply, mul_one, dualLift_apply]
  rw [this, LinearMap.trace_transpose']
  rfl

/-- The Howlett–Lehrer labelling of `R^G_1(1) = k[G]` for `G = W(λ) = R ⋊ C` of exponent `2`,
at `u = 1`, `f = g = id`: `label η = η`, `T_w = a_w` left translation, `η' = η`. -/
def regularLabelling (hinv : ∀ w : R ⋊[φ] C, w⁻¹ = w) :
    Representation.HowlettLehrerLabelling (k := k) (G := R ⋊[φ] C) cs φ (regularRep k)
      (regularT cs φ k) (fun _ : B ↦ (1 : k)) k (RingHom.id k) (RingHom.id k) where
  basis := regularBasis cs φ k
  basis_one := Subtype.ext (map_one (leftMul k))
  basis_inr x w := Subtype.ext <| by
    change leftMul k (inr x * w) = cs.genericHeckeOperator φ k (fun _ ↦ 1) (.inr x) * leftMul k w
    rw [genericHeckeOperator_inr, map_mul]
  basis_inl i w _ := Subtype.ext <| by
    change leftMul k (inl (cs.simple i) * w) =
      cs.genericHeckeOperator φ k (fun _ ↦ 1) (.inl i) * leftMul k w
    rw [genericHeckeOperator_inl, map_mul]
  specialise := regularSpecialise cs φ k
  specialise_algebraMap a := by
    refine Action.Hom.ext (FGModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_))
    change (algebraMap k (Module.End k _) a) x = _
    simp [Algebra.algebraMap_eq_smul_one]
    rfl
  T_eq _ := rfl
  linearIndependent_T := linearIndependent_regularT cs φ k
  span_T := span_regularT cs φ k
  label η := η
  genericDim η := Module.finrank k η
  genericRep η := regularGenericRep cs φ k η
  generic η w := η.character w
  generic_trace η _ w := by
    rw [Algebra.algebraMap_self, RingHom.id_apply, FDRep.character,
      LinearMap.trace_eq_matrix_trace k (Module.finBasis k η)]
    change _ = (LinearMap.toMatrix _ _ (evalRep η (leftMul k w (Finsupp.single 1 1)))).trace
    rw [leftMul_single, mul_one, evalRep_single, one_smul]
  T_one := by
    change regularSpecialise cs φ k (regularBasis cs φ k 1) = 1
    rw [show regularBasis cs φ k 1 = 1 from Subtype.ext (map_one (leftMul k)), map_one]
  generic_one η _ := η.char_one
  generic_spec _ _ _ := rfl
  simple_label _ h := h
  trace_label η _ w := by
    refine (trace_rightComp_regularT cs φ k η w).trans ?_
    rw [hinv]
    rfl
  injective _ _ _ _ h := h
  surjective X hX _ := ⟨X, hX, ⟨Iso.refl _⟩⟩

end Coxeter

/-- The Coxeter matrix of type `A₁`. -/
abbrev typeA1 : CoxeterMatrix (Fin 1) := CoxeterMatrix.A 1

theorem typeA1_cases (r : typeA1.Group) : r = 1 ∨ r = typeA1.toCoxeterSystem.simple 0 := by
  refine typeA1.toCoxeterSystem.simple_induction
    (p := fun r ↦ r = 1 ∨ r = typeA1.toCoxeterSystem.simple 0) r (fun i ↦ Or.inr ?_) (Or.inl rfl) ?_
  · rw [Fin.fin_one_eq_zero i]
  · rintro a b (rfl | rfl) (rfl | rfl)
    · exact Or.inl (one_mul 1)
    · exact Or.inr (one_mul _)
    · exact Or.inr (mul_one _)
    · exact Or.inl (typeA1.toCoxeterSystem.simple_mul_simple_self 0)

instance : Finite typeA1.Group :=
  Finite.of_surjective (fun b : Bool ↦ if b then typeA1.toCoxeterSystem.simple 0 else 1)
    fun r ↦ by rcases typeA1_cases r with rfl | rfl; exacts [⟨false, rfl⟩, ⟨true, rfl⟩]

/-- `W(λ) = R ⋊ C = S₂ × C₂`, `C = C₂` acting trivially on `R = ⟨s⟩`. -/
abbrev kleinW : Type :=
  typeA1.Group ⋊[(1 : Multiplicative (ZMod 2) →* MulAut typeA1.Group)] Multiplicative (ZMod 2)

instance : Finite kleinW := Finite.of_equiv _ SemidirectProduct.equivProd.symm

theorem kleinW_inv (w : kleinW) : w⁻¹ = w := by
  have hC : ∀ x : Multiplicative (ZMod 2), x⁻¹ = x := by decide
  refine SemidirectProduct.ext ?_ (by rw [inv_right, hC])
  rw [inv_left, MonoidHom.one_apply, MulAut.one_apply]
  rcases typeA1_cases w.left with h | h <;> rw [h]
  · exact inv_one
  · exact typeA1.toCoxeterSystem.inv_simple 0

/-- The Howlett–Lehrer labelling of the principal series `R^G_1(1) = ℚ[G]` of `G = S₂ × C₂`
(`L = 1`, `λ = 1`, `W(λ) = G = R ⋊ C` with `R` of type `A₁`, `C = C₂`), over `k = A = K = ℚ`
at `u = 1`, `f = g = id`: `a_w` and `T_w` are left translation by `w` on the regular
representation `V = ℚ[G]` (`G` acting by right translation), `{T_w}` is a basis of
`End_G(V) ≅ ℚ[W(λ)]`, each of the simple `η` labels itself with multiplicity space
`Hom_G(η, V) ≅ η^*`, and `η' = η`. -/
def kleinLabelling :
    Representation.HowlettLehrerLabelling (k := ℚ) (G := kleinW) typeA1.toCoxeterSystem
      (1 : Multiplicative (ZMod 2) →* MulAut typeA1.Group) (regularRep ℚ)
      (regularT typeA1.toCoxeterSystem 1 ℚ) (fun _ : Fin 1 ↦ (1 : ℚ)) ℚ
      (RingHom.id ℚ) (RingHom.id ℚ) :=
  regularLabelling typeA1.toCoxeterSystem 1 ℚ kleinW_inv

end RT.Witnesses.RepresentationTheory.FiniteReductive.HarishChandraSeries
