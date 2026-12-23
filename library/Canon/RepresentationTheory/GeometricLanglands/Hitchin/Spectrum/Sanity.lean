import Canon.RepresentationTheory.GeometricLanglands.Hitchin.Spectrum
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.RingTheory.PowerSeries.Basic

universe u

noncomputable section

open CategoryTheory TensorProduct AlgebraicGeometry Module

namespace HitchinSpectrumSanity

section Hitchin

/-- For `Ω` free with basis `ι`, `Hitch_x` is free of rank `Σᵢ |ι|^{dᵢ}`. -/
theorem finrank_localHitchinSpace (O Ω : Type*) [CommRing O] [Nontrivial O] [AddCommGroup Ω]
    [Module O Ω] {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι O Ω) {r : ℕ}
    (d : Fin r → ℕ) :
    Module.finrank O (localHitchinSpace O Ω d) = ∑ i, Fintype.card ι ^ d i := by
  rw [Module.finrank_eq_card_basis (Pi.basis fun i ↦ Basis.piTensorProduct fun _ : Fin (d i) ↦ b)]
  simp only [Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin]

/-- For `O_x = ℚ[[t]]` and `Ω = ω_{O_x}` free of rank one (on `dt`), `Hitch_x` for `GL_n` is free
of rank `n` over `O_x`.
Catalogue: rt-def-local-hitchin-space-point. -/
theorem localHitchinSpaceGL_finrank_powerSeries (n : ℕ) :
    Module.finrank (PowerSeries ℚ) (localHitchinSpaceGL (PowerSeries ℚ) (PowerSeries ℚ) n) = n := by
  rw [finrank_localHitchinSpace _ _ (Basis.singleton Unit (PowerSeries ℚ))]
  simp

/-- The degrees are `1, …, n`: for `Ω` free of rank 2, `Hitch_x` for `GL_2` has rank `2 + 4 = 6`.
Catalogue: rt-def-local-hitchin-space-point. -/
theorem localHitchinSpaceGL_two_finrank :
    Module.finrank ℚ (localHitchinSpaceGL ℚ (Fin 2 → ℚ) 2) = 6 := by
  rw [finrank_localHitchinSpace _ _ (Pi.basisFun ℚ (Fin 2))]
  simp [Fin.sum_univ_two]

/-- Degenerate case `GL_0`: `Hitch_x` is the point.
Catalogue: rt-def-local-hitchin-space-point. -/
theorem localHitchinSpaceGL_zero (O Ω : Type*) [CommRing O] [AddCommGroup Ω] [Module O Ω] :
    Subsingleton (localHitchinSpaceGL O Ω 0) :=
  inferInstance

end Hitchin

section PointModule

variable {k D : Type*} [Field k] [Ring D] [Algebra k D] (A : Subalgebra k D) (σ : A →ₐ[k] k)

/-- `A` acts on the generator `1 ∈ F_σ` through the character `σ`: `[a] = [σ(a)]`.
Catalogue: rt-con-d-module-attached-point-spectrum-qcis. -/
theorem pointModule_mk_of_mem (a : A) :
    (Submodule.Quotient.mk (a : D) : A.pointModule σ) =
      Submodule.Quotient.mk (algebraMap k D (σ a)) :=
  (Submodule.Quotient.eq _).mpr <| Submodule.subset_span
    ⟨a - algebraMap k A (σ a), by simp [RingHom.mem_ker], by simp⟩

/-- `F_σ ≠ 0` when `σ` extends to a character `χ` of `D` (e.g. `D` commutative, `A = D`).
Catalogue: rt-con-d-module-attached-point-spectrum-qcis. -/
theorem pointModule_mk_one_ne_zero (χ : D →ₐ[k] k) (hχ : ∀ a : A, χ a = σ a) :
    (Submodule.Quotient.mk 1 : A.pointModule σ) ≠ 0 := by
  intro h
  rw [Submodule.Quotient.mk_eq_zero] at h
  have key : ∀ x ∈ Submodule.span D (Subtype.val '' (RingHom.ker σ : Set A)), χ x = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      rw [hχ]
      exact RingHom.mem_ker.mp ha
    | zero => exact map_zero χ
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul d x _ hx => rw [smul_eq_mul, map_mul, hx, mul_zero]
  exact one_ne_zero ((map_one χ).symm.trans (key 1 h))

end PointModule

section BaseChange

variable {Γ D : Type u} [CommRing Γ] [Ring D] (ζ : Γ →+* D)

/-- Balancing: in `D ⊗_Γ M`, `[ζ(a) ⊗ m] = [1 ⊗ a m]`.
Catalogue: rt-con-functor-fun-op-lg-modules-d-h-modules-bun-g. -/
theorem baseChangeAlong_balanced (M : ModuleCat Γ) (a : Γ) (m : M) :
    (Submodule.Quotient.mk (ζ a ⊗ₜ m) : (ModuleCat.baseChangeAlong ζ).obj M) =
      Submodule.Quotient.mk (1 ⊗ₜ (a • m)) :=
  (Submodule.Quotient.eq _).mpr (Submodule.subset_span ⟨a, m, rfl⟩)

/-- `D ⊗_ℤ Γ → D`, `d ⊗ a ↦ d ζ(a)`, as a `D`-linear map. -/
def mulRightMap : D ⊗[ℤ] Γ →ₗ[D] D where
  toFun := TensorProduct.lift ((LinearMap.mul ℤ D).compl₂ ζ.toAddMonoidHom.toIntLinearMap)
  map_add' := map_add _
  map_smul' d x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul d' a => simp [TensorProduct.smul_tmul', mul_assoc]
    | add x y hx hy => simp only [smul_add, map_add, hx, hy, RingHom.id_apply]

/-- `D ⊗_Γ Γ ≅ D`: the functor sends the free module of rank one to the free module of rank one.
Catalogue: rt-con-functor-fun-op-lg-modules-d-h-modules-bun-g. -/
theorem baseChangeAlong_obj_self :
    Nonempty ((ModuleCat.baseChangeAlong ζ).obj (ModuleCat.of Γ Γ) ≅ ModuleCat.of D D) := by
  let p := Submodule.span D (ModuleCat.baseChangeBalancingRelations ζ Γ)
  let f : (D ⊗[ℤ] Γ) ⧸ p →ₗ[D] D := p.liftQ (mulRightMap ζ) <| Submodule.span_le.mpr <| by
    rintro _ ⟨a, m, rfl⟩
    simp [mulRightMap]
  let g : D →ₗ[D] (D ⊗[ℤ] Γ) ⧸ p := LinearMap.toSpanSingleton D _ (Submodule.Quotient.mk (1 ⊗ₜ 1))
  have hfg : ∀ d, f (g d) = d := fun d ↦ by simp [f, g, mulRightMap]
  have hgf : ∀ x, g (f x) = x := fun x ↦ by
    induction x using Submodule.Quotient.induction_on with | _ x => ?_
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul d a =>
      have h1 : (Submodule.Quotient.mk (ζ a ⊗ₜ (1 : Γ)) : (D ⊗[ℤ] Γ) ⧸ p) =
          Submodule.Quotient.mk (1 ⊗ₜ a) := by
        simpa using (Submodule.Quotient.eq p).mpr (Submodule.subset_span
          (⟨a, (1 : Γ), rfl⟩ : ζ a ⊗ₜ[ℤ] (1 : Γ) - 1 ⊗ₜ (a • (1 : Γ)) ∈
            ModuleCat.baseChangeBalancingRelations ζ Γ))
      have h2 := congrArg (d • ·) h1
      simp only [← Submodule.Quotient.mk_smul, TensorProduct.smul_tmul', smul_eq_mul,
        mul_one] at h2
      refine Eq.trans ?_ h2
      simp [f, g, mulRightMap, ← Submodule.Quotient.mk_smul, TensorProduct.smul_tmul']
    | add x y hx hy => simp only [Submodule.Quotient.mk_add, map_add] at hx hy ⊢; rw [hx, hy]
  exact ⟨LinearEquiv.toModuleIso
    { f with invFun := g, left_inv := hgf, right_inv := hfg }⟩

variable (k V L : Type u) [Field k] [AddCommGroup V] [Module k V] [AddCommGroup L] [Module k L]
  (ι : SymmetricAlgebra k L →+* D) (s : Module.Dual k V ≃ₗ[k] L)

/-- The identification `Fun H⁰(X, Ω) ≅ D_Jac` is Serre duality: the linear function `φ` acts on
`G(M)` as the invariant vector field `s(φ)`, `[s(φ) ⊗ m] = [1 ⊗ φ m]`.
Catalogue: rt-con-fourier-mukai-transform-restricted-o-modules-supported-h-0-l. -/
theorem fourierMukaiRestricted_serre (M : ModuleCat (SymmetricAlgebra k (Module.Dual k V)))
    (φ : Module.Dual k V) (m : M) :
    (Submodule.Quotient.mk (ι (SymmetricAlgebra.ι k L (s φ)) ⊗ₜ m) :
        (ModuleCat.fourierMukaiRestricted k V L ι s).obj M) =
      Submodule.Quotient.mk (1 ⊗ₜ (SymmetricAlgebra.ι k (Module.Dual k V) φ • m)) := by
  have := baseChangeAlong_balanced
    (ι.comp (SymmetricAlgebra.lift (SymmetricAlgebra.ι k L ∘ₗ s.toLinearMap))) M
    (SymmetricAlgebra.ι k (Module.Dual k V) φ) m
  simpa using this

/-- `G` sends the free `Fun H⁰(X, Ω)`-module of rank one to `D`.
Catalogue: rt-con-fourier-mukai-transform-restricted-o-modules-supported-h-0-l. -/
theorem fourierMukaiRestricted_obj_self :
    Nonempty ((ModuleCat.fourierMukaiRestricted k V L ι s).obj
      (ModuleCat.of _ (SymmetricAlgebra k (Module.Dual k V))) ≅ ModuleCat.of D D) :=
  baseChangeAlong_obj_self _

end BaseChange

section Twist

open MulAction

variable (Gr T GO Y : Type*) [Group Gr] [MulAction Grᵐᵒᵖ T] [Group GO] [MulAction Gr Y]
  [MulAction GO Y] [SMulCommClass GO Gr Y]

/-- The class `[t, y] ∈ T ×^{G_gr} Y`. -/
def twistMk (t : T) (y : Y) : Twist Gr T Y := Quotient.mk (twistSetoid Gr T Y) (t, y)

/-- If `G_gr` acts trivially on `Y`, then `y ↦ [t₀, y]` is a bijection `Y ≃ T ×^{G_gr} Y`: the
twist is trivial.
Catalogue: rt-con-spin-twisted-local-stacks-bun-x-g-bun-x-g. -/
theorem twist_bijective_of_trivial [IsPretransitive Grᵐᵒᵖ T] (htriv : ∀ (h : Gr) (y : Y), h • y = y)
    (t₀ : T) : Function.Bijective (twistMk Gr T Y t₀) := by
  refine ⟨fun y y' hy ↦ ?_, fun x ↦ Quotient.inductionOn x fun ⟨t, y⟩ ↦ ?_⟩
  · obtain ⟨h, -, h₂⟩ := Quotient.exact (s := twistSetoid Gr T Y) hy
    exact (h₂.trans (htriv h y)).symm
  · obtain ⟨h, rfl⟩ := exists_smul_eq Grᵐᵒᵖ t₀ t
    refine ⟨y, ?_⟩
    show Quotient.mk (twistSetoid Gr T Y) (t₀, y) = Quotient.mk _ (h • t₀, y)
    exact Quotient.sound ⟨MulOpposite.unop h⁻¹, by simp, (htriv _ y).symm⟩

/-- `G(O)` acts on the twist through `Y`: `g · [t, y] = [t, g y]`.
Catalogue: rt-con-spin-twisted-local-stacks-bun-x-g-bun-x-g. -/
theorem twist_smul_mk (g : GO) (t : T) (y : Y) :
    g • twistMk Gr T Y t y = twistMk Gr T Y t (g • y) :=
  rfl

/-- If `G(O)` acts transitively on `Y` and `T` is a `G_gr(O)`-torsor, `Bun^X_G(D, D*)` is connected.
Catalogue: rt-con-spin-twisted-local-stacks-bun-x-g-bun-x-g. -/
theorem spinTwistedLocalStack_isConnected [Nonempty T] [IsPretransitive Grᵐᵒᵖ T] [Nonempty Y]
    [IsPretransitive GO Y] : IsConnected (spinTwistedLocalStack Gr T GO Y) := by
  have : Nonempty (Twist Gr T Y) := ⟨twistMk Gr T Y (Classical.arbitrary T) (Classical.arbitrary Y)⟩
  have : IsPretransitive GO (Twist Gr T Y) := ⟨fun x x' ↦ Quotient.inductionOn₂ x x'
    fun ⟨t, y⟩ ⟨t', y'⟩ ↦ by
      obtain ⟨c, hc⟩ := exists_smul_eq Grᵐᵒᵖ t' t
      obtain ⟨g, hg⟩ := exists_smul_eq GO y (MulOpposite.unop c⁻¹ • y')
      refine ⟨g, ?_⟩
      show Quotient.mk (twistSetoid Gr T Y) (t, g • y) = Quotient.mk _ (t', y')
      refine Quotient.sound ⟨MulOpposite.unop c, ?_, ?_⟩
      · simpa using hc.symm
      · change y' = MulOpposite.unop c • g • y
        rw [hg, smul_smul]
        simp⟩
  infer_instance

variable {Gr T GO Y} {Y' : Type*} [MulAction Gr Y'] [MulAction GO Y'] [SMulCommClass GO Gr Y']

/-- For injective `f`, the induced map of twists `[t, y] ↦ [t, f y]` is injective. -/
theorem twist_map_injective (f : Y →[Gr] Y') (hf : Function.Injective f) :
    Function.Injective (Twist.map (T := T) f) := by
  intro x x'
  refine Quotient.inductionOn₂ x x' fun ⟨t, y⟩ ⟨t', y'⟩ h ↦ ?_
  obtain ⟨c, h₁, h₂⟩ := Quotient.exact (s := twistSetoid Gr T Y') h
  exact Quotient.sound ⟨c, h₁, hf (h₂.trans (map_smul f c y).symm)⟩

/-- The points-level shadow of the closed embedding `i : Bun^X_G(D) ↪ Bun^X_G(D, D*)`: for an
injective equivariant `f : Y → Y'` (e.g. `X(O) ↪ X(F)`), the induced functor of spin-twisted local
stacks is injective on objects and faithful.
Catalogue: rt-con-spin-twisted-local-stacks-bun-x-g-bun-x-g. -/
theorem spinTwistedLocalStack_map_injective_faithful (f : Y →[Gr] Y')
    (hf : ∀ (g : GO) (y : Y), f (g • y) = g • f y) (hinj : Function.Injective f) :
    Function.Injective (spinTwistedLocalStack.map (T := T) f hf).obj ∧
      (spinTwistedLocalStack.map (T := T) f hf).Faithful :=
  ⟨fun _ _ h ↦ (ActionCategory.objEquiv GO _).symm.injective
      (twist_map_injective f hinj ((ActionCategory.objEquiv GO _).injective h)),
    ⟨fun h ↦ Subtype.ext (congrArg Subtype.val h :)⟩⟩

end Twist

section Canonical

open VertexOperator

variable {k V W U : Type*} [CommRing k] [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W] (A₀ : VertexAlgebra k V) (e : U → W ≃ₗ[k] V)

/-- The canonical structure is unique (it depends on no choice).
Catalogue: rt-con-canonical-vertex-algebra-structure-ind-fun-independent-n-u. -/
theorem canonicalStateField_subsingleton [Nonempty U] :
    Subsingleton (VertexOperator.TorsorStateField A₀ e) := by
  refine ⟨fun F F' ↦ ?_⟩
  obtain ⟨u⟩ := ‹Nonempty U›
  have hY : F.Y = F'.Y := LinearMap.ext fun w ↦ HVertexOperator.coeff_inj <| funext fun n ↦
    LinearMap.ext fun w' ↦
      (e u).injective ((F.transport u w w' n).trans (F'.transport u w w' n).symm)
  have hv : F.vacuum = F'.vacuum :=
    (e u).injective ((F.transport_vacuum u).trans (F'.transport_vacuum u).symm)
  have hT : F.translation = F'.translation := LinearMap.ext fun w ↦
    (e u).injective ((LinearMap.congr_fun (F.transport_translation u) w).trans
      (LinearMap.congr_fun (F'.transport_translation u) w).symm)
  obtain ⟨⟨v, T, Y, _, _, _, _, _, _⟩, _, _, _⟩ := F
  obtain ⟨⟨v', T', Y', _, _, _, _, _, _⟩, _, _, _⟩ := F'
  dsimp only at hY hv hT
  subst hY hv hT
  rfl

/-- If two identifications transport the fields of `M^g` to different fields, there is no
canonical structure.
Catalogue: rt-con-canonical-vertex-algebra-structure-ind-fun-independent-n-u. -/
theorem canonicalStateField_isEmpty (u u' : U) (w w' : W) (n : ℤ)
    (hne : (e u).symm (HVertexOperator.coeff (A₀.Y (e u w)) n (e u w')) ≠
      (e u').symm (HVertexOperator.coeff (A₀.Y (e u' w)) n (e u' w'))) :
    IsEmpty (VertexOperator.TorsorStateField A₀ e) :=
  ⟨fun F ↦ hne <| (((e u).eq_symm_apply).mpr (F.transport u w w' n)).symm.trans
    (((e u').eq_symm_apply).mpr (F.transport u' w w' n))⟩

/-- For the trivial torsor (`U = pt`, `e = id`) the canonical structure is that of `M^g`.
Catalogue: rt-con-canonical-vertex-algebra-structure-ind-fun-independent-n-u. -/
theorem canonicalStateField_refl :
    Nonempty (VertexOperator.TorsorStateField A₀ fun _ : Unit ↦ LinearEquiv.refl k V) :=
  ⟨{ toVertexAlgebra := A₀
     transport := fun _ _ _ _ ↦ rfl
     transport_vacuum := fun _ ↦ rfl
     transport_translation := fun _ ↦ LinearMap.ext fun _ ↦ rfl }⟩

/-- Every identification `e u` is an isomorphism of vertex algebras `W ≅ M^g`: it and its inverse
are vertex algebra homomorphisms.
Catalogue: rt-con-canonical-vertex-algebra-structure-ind-fun-independent-n-u. -/
theorem canonicalStateField_iso (F : VertexOperator.TorsorStateField A₀ e) (u : U) :
    ∃ (φ : VertexAlgebra.Hom F.toVertexAlgebra A₀) (ψ : VertexAlgebra.Hom A₀ F.toVertexAlgebra),
      φ.toLinearMap = (e u).toLinearMap ∧ ψ.toLinearMap = (e u).symm.toLinearMap := by
  refine ⟨{ toLinearMap := (e u).toLinearMap
            map_vacuum := F.transport_vacuum u
            comp_translation := F.transport_translation u
            map_ncoeff := fun a b n ↦ by
              rw [ncoeff_apply, ncoeff_apply]
              exact F.transport u a b (-n - 1)
            map_mem := fun _ h ↦ nomatch h },
    { toLinearMap := (e u).symm.toLinearMap
      map_vacuum := (e u).symm_apply_eq.mpr (F.transport_vacuum u).symm
      comp_translation := LinearMap.ext fun a ↦ by
        show (e u).symm (A₀.translation a) = F.translation ((e u).symm a)
        have h := LinearMap.congr_fun (F.transport_translation u) ((e u).symm a)
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h
        rw [LinearEquiv.symm_apply_eq, h]
      map_ncoeff := fun a b n ↦ by
        show (e u).symm _ = _
        rw [LinearEquiv.symm_apply_eq, ncoeff_apply, ncoeff_apply, F.transport]
        simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
      map_mem := fun _ h ↦ nomatch h },
    rfl, rfl⟩

end Canonical

section JetModel

open MvPolynomial

/-- `Fun(𝔾_a[[t]]) = ℚ[x₀, x₁, …]`, `xᵢ` the `i`-th jet coordinate. -/
abbrev JetFun : Type := MvPolynomial ℕ ℚ

/-- The translation operator `T`, the derivation `xᵢ ↦ (i+1) x_{i+1}`. -/
def jetT : Derivation ℚ JetFun JetFun :=
  mkDerivation ℚ fun i ↦ ((i + 1 : ℕ) : ℚ) • X (i + 1)

/-- The divided power `T^{(m)} = T^m / m!`. -/
def jetDiv (m : ℕ) : JetFun →ₗ[ℚ] JetFun :=
  ((m.factorial : ℚ)⁻¹) • ((jetT : JetFun →ₗ[ℚ] JetFun) ^ m)

/-- The modes of `Y(f, z) = Σ_{m ≥ 0} z^m (T^{(m)} f) ·`. -/
def jetCoeff (f : JetFun) (n : ℤ) : Module.End ℚ JetFun :=
  if 0 ≤ n then LinearMap.mulLeft ℚ (jetDiv n.toNat f) else 0

/-- `Y(f, z) g` has no poles. -/
theorem jetCoeff_bddBelow (f g : JetFun) :
    BddBelow (Function.support fun n ↦ jetCoeff f n g) := by
  refine ⟨0, fun n hn ↦ ?_⟩
  by_contra h
  exact hn (by simp [jetCoeff, if_neg h])

/-- The state-field map of the commutative vertex algebra `Fun(𝔾_a[[t]])`. -/
def jetY : JetFun →ₗ[ℚ] VertexOperator ℚ JetFun where
  toFun f := VertexOperator.of_coeff (jetCoeff f) (jetCoeff_bddBelow f)
  map_add' f g := HVertexOperator.coeff_inj <| by
    rw [map_add]
    funext n
    show jetCoeff (f + g) n = jetCoeff f n + jetCoeff g n
    unfold jetCoeff
    split_ifs
    · ext x
      simp [add_mul]
    · simp
  map_smul' c f := HVertexOperator.coeff_inj <| by
    rw [map_smul]
    funext n
    show jetCoeff (c • f) n = c • jetCoeff f n
    unfold jetCoeff
    split_ifs
    · ext x
      simp
    · simp

open VertexOperator in
theorem jetY_ncoeff (f : JetFun) (n : ℤ) : (jetY f)[[n]] = jetCoeff f (-n - 1) := by
  rw [ncoeff_apply]
  rfl

theorem jetT_jetDiv (m : ℕ) (f : JetFun) :
    jetT (jetDiv m f) = ((m + 1 : ℕ) : ℚ) • jetDiv (m + 1) f := by
  simp only [jetDiv, LinearMap.smul_apply, Derivation.map_smul, pow_succ', Module.End.mul_apply,
    Derivation.coeFn_coe, smul_smul, Nat.factorial_succ, Nat.cast_mul]
  congr 1
  field_simp

theorem jetDiv_one (m : ℕ) : jetDiv m 1 = if m = 0 then 1 else 0 := by
  cases m with
  | zero => simp [jetDiv]
  | succ m => simp [jetDiv, pow_succ, Module.End.mul_apply]

open VertexOperator in
theorem jetY_ncoeff_eq_mulLeft (f : JetFun) (n : ℤ) :
    ∃ x, (jetY f)[[n]] = LinearMap.mulLeft ℚ x := by
  rw [jetY_ncoeff]
  unfold jetCoeff
  split_ifs
  · exact ⟨_, rfl⟩
  · exact ⟨0, (LinearMap.mulLeft_zero_eq_zero _ _).symm⟩

open VertexOperator in
/-- `Fun(𝔾_a[[t]])` as a vertex algebra: vacuum `1`, translation `T`, `Y(f, z) g = (e^{zT} f) g`;
all modes are multiplication operators, so locality holds with `N = 0`. -/
def jetVertexAlgebra : VertexAlgebra ℚ JetFun where
  vacuum := 1
  translation := jetT
  Y := jetY
  Y_vacuum n := by
    rw [jetY_ncoeff]
    unfold jetCoeff
    by_cases hn : n = -1
    · subst hn
      simp [jetDiv, LinearMap.mulLeft_one]
      rfl
    · rw [if_neg hn]
      split_ifs with h
      · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le h
        rw [hm, Int.toNat_natCast, jetDiv_one, if_neg (by omega), LinearMap.mulLeft_zero_eq_zero]
      · rfl
  ncoeff_vacuum a n hn := by
    rw [jetY_ncoeff]
    unfold jetCoeff
    rw [if_neg (by omega)]
    rfl
  ncoeff_neg_one_vacuum a := by
    rw [jetY_ncoeff]
    simp [jetCoeff, jetDiv]
  translation_vacuum := jetT.map_one_eq_zero
  lie_translation a n := by
    refine LinearMap.ext fun g ↦ ?_
    rw [LieRing.of_associative_ring_bracket, jetY_ncoeff, jetY_ncoeff]
    show jetT (jetCoeff a (-n - 1) g) - jetCoeff a (-n - 1) (jetT g) =
      (-n) • jetCoeff a (-(n - 1) - 1) g
    unfold jetCoeff
    split_ifs with h₁ h₂ h₂
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le h₁
      have hm' : -(n - 1) - 1 = ((m + 1 : ℕ) : ℤ) := by omega
      have hn : -n = ((m + 1 : ℕ) : ℤ) := by omega
      rw [hm, hm', hn, Int.toNat_natCast, Int.toNat_natCast]
      simp only [LinearMap.mulLeft_apply, Derivation.leibniz, jetT_jetDiv, smul_eq_mul,
        Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
      ring
    · omega
    · obtain rfl : n = 0 := by omega
      simp
    · simp
  locality a b := ⟨0, fun m n ↦ by
    obtain ⟨x, hx⟩ := jetY_ncoeff_eq_mulLeft a (m + (0 : ℕ) - (0 : ℕ))
    obtain ⟨y, hy⟩ := jetY_ncoeff_eq_mulLeft b (n + (0 : ℕ))
    simp only [zero_add, Finset.sum_range_one, pow_zero, Nat.choose_self, Nat.cast_one, mul_one,
      one_smul, LieRing.of_associative_ring_bracket, hx, hy]
    rw [sub_eq_zero]
    refine LinearMap.ext fun g ↦ ?_
    simp only [Module.End.mul_apply, LinearMap.mulLeft_apply]
    ring⟩

/-- The translation `x₀ ↦ x₀ + u` by a point `u` of `𝔾_a`. -/
def jetShift (u : ℚ) : JetFun →ₐ[ℚ] JetFun :=
  aeval fun i ↦ if i = 0 then X 0 + C u else X i

theorem jetShift_X (u : ℚ) (i : ℕ) :
    jetShift u (X i) = if i = 0 then X 0 + C u else X i := by
  simp [jetShift]

theorem jetShift_comp (u v : ℚ) : (jetShift u).comp (jetShift v) = jetShift (u + v) := by
  refine algHom_ext fun i ↦ ?_
  by_cases hi : i = 0
  · subst hi
    simp [jetShift_X, add_assoc]
  · simp [jetShift_X, hi]

theorem jetShift_zero : jetShift 0 = AlgHom.id ℚ JetFun :=
  algHom_ext fun i ↦ by by_cases hi : i = 0 <;> simp [jetShift_X, hi]

/-- The identification `Fun(U[[t]]) ≃ Fun(N₊[[t]])` given by the point `u` of `U = 𝔸¹`. -/
def jetShiftEquiv (u : ℚ) : JetFun ≃ₐ[ℚ] JetFun :=
  AlgEquiv.ofAlgHom (jetShift u) (jetShift (-u))
    (by rw [jetShift_comp, add_neg_cancel, jetShift_zero])
    (by rw [jetShift_comp, neg_add_cancel, jetShift_zero])

/-- The identifications as linear equivalences, indexed by the points of the torsor `U = ℚ`. -/
def jetTorsorId (u : ℚ) : JetFun ≃ₗ[ℚ] JetFun := (jetShiftEquiv u).toLinearEquiv

theorem jetShift_jetT (u : ℚ) (f : JetFun) : jetShift u (jetT f) = jetT (jetShift u f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [jetT, derivation_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    have hX : jetShift u (jetT (X i)) = jetT (jetShift u (X i)) := by
      by_cases hi : i = 0
      · subst hi
        simp [jetT, jetShift_X, mkDerivation_X, derivation_C]
      · simp [jetT, jetShift_X, mkDerivation_X, hi]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hp, hX]

theorem jetShift_jetDiv (u : ℚ) (m : ℕ) (f : JetFun) :
    jetShift u (jetDiv m f) = jetDiv m (jetShift u f) := by
  have hpow : ∀ g : JetFun, jetShift u (((jetT : JetFun →ₗ[ℚ] JetFun) ^ m) g) =
      ((jetT : JetFun →ₗ[ℚ] JetFun) ^ m) (jetShift u g) := by
    induction m with
    | zero => intro g; rfl
    | succ m ih =>
      intro g
      rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply]
      simp only [Derivation.coeFn_coe] at ih ⊢
      rw [jetShift_jetT, ih]
  simp only [jetDiv, LinearMap.smul_apply, map_smul, hpow]

/-- The canonical structure on `Fun(U[[t]])` for the `𝔾_a`-torsor `U = 𝔸¹`: the commutative vertex
algebra `Fun(𝔾_a[[t]])` (vacuum `1`, translation `T`), which every identification `x₀ ↦ x₀ + u`
transports to itself.
See more: frenkel-langlands-loop-groups, §5.4.2, p. 145 (`N₊ = 𝔾_a`, classical `Fun N₊[[t]]`).
Catalogue: rt-con-canonical-vertex-algebra-structure-ind-fun-independent-n-u. -/
def jetTorsorStateField : VertexOperator.TorsorStateField jetVertexAlgebra jetTorsorId where
  toVertexAlgebra := jetVertexAlgebra
  transport u w w' n := by
    show jetShift u (jetCoeff w n w') = jetCoeff (jetShift u w) n (jetShift u w')
    unfold jetCoeff
    split_ifs
    · simp [jetShift_jetDiv]
    · simp
  transport_vacuum u := map_one (jetShiftEquiv u)
  transport_translation u := LinearMap.ext fun f ↦ jetShift_jetT u f

/-- The identifications genuinely differ: `x₀ ↦ x₀ + 1` is not `x₀ ↦ x₀`. -/
theorem jetTorsorId_ne : jetTorsorId 0 ≠ jetTorsorId 1 := by
  intro h
  have := congrArg (fun e : JetFun ≃ₗ[ℚ] JetFun ↦ e (X 0)) h
  simp only [jetTorsorId, AlgEquiv.toLinearEquiv_apply] at this
  change jetShift 0 (X 0) = jetShift 1 (X 0) at this
  simp [jetShift_X] at this

/-- The state-field map is not trivial: `Y(x₀, z) 1 = x₀ + x₁ z + ⋯` has `z¹`-mode `x₁`. -/
theorem jetY_coeff_one_X : HVertexOperator.coeff (jetY (X 0)) 1 1 = X 1 := by
  show jetCoeff (X 0) 1 1 = X 1
  simp [jetCoeff, jetDiv, jetT, mkDerivation_X]

end JetModel

section Transverse

open ObjectProperty

variable {C C₁ C₂ : Type*} [Category C] [Category C₁] [Category C₂] (e₁ : C ≌ C₁) (e₂ : C₁ ≌ C₂)
  (P : ObjectProperty C₂) [P.IsClosedUnderIsomorphisms]

/-- `(ĝ-mod)_trans` is closed under isomorphisms.
Catalogue: rt-con-explicit-description-trans-via-borel-factorization. -/
theorem borelTransverse_isClosedUnderIsomorphisms :
    (borelTransverse e₁ e₂ P).IsClosedUnderIsomorphisms := by
  unfold borelTransverse
  infer_instance

/-- `(ĝ-mod)_trans` is the essential image of `P` under the inverse of the chain.
Catalogue: rt-con-explicit-description-trans-via-borel-factorization. -/
theorem borelTransverse_eq_map : borelTransverse e₁ e₂ P = P.map (e₁.trans e₂).inverse := by
  funext X
  apply propext
  constructor
  · intro hX
    exact ⟨_, hX, ⟨((e₁.trans e₂).unitIso.app X).symm⟩⟩
  · rintro ⟨Y, hY, ⟨i⟩⟩
    exact P.prop_of_iso (((e₁.trans e₂).counitIso.app Y).symm ≪≫ (e₁.trans e₂).functor.mapIso i) hY

end Transverse

section Isogeny

variable {E G : Type*} [Group E] [Group G] (π : E →* G)

/-- The cover factors: `G̃ → G^fin → G` is `π`.
Catalogue: rt-con-intermediate-isogenies-t-fin-g-fin. -/
theorem intermediateIsogeny_comp_mk (Zfin : Subgroup E) [Zfin.Normal] (h : Zfin ≤ π.ker) :
    (π.intermediateIsogeny Zfin h).comp (QuotientGroup.mk' Zfin) = π :=
  MonoidHom.ext fun g ↦ QuotientGroup.lift_mk' (N := Zfin) h g

/-- Exactness `0 → Z/Z^fin → G^fin → G`: the kernel of the intermediate isogeny is the image of `Z`.
Catalogue: rt-con-intermediate-isogenies-t-fin-g-fin. -/
theorem intermediateIsogeny_ker (Zfin : Subgroup E) [Zfin.Normal] (h : Zfin ≤ π.ker) :
    (π.intermediateIsogeny Zfin h).ker = π.ker.map (QuotientGroup.mk' Zfin) :=
  QuotientGroup.ker_lift _ _ _

/-- Degenerate case `Z^fin = Z`: `G^fin → G` is injective.
Catalogue: rt-con-intermediate-isogenies-t-fin-g-fin. -/
theorem intermediateIsogeny_injective_ker :
    Function.Injective (π.intermediateIsogeny π.ker le_rfl) :=
  QuotientGroup.kerLift_injective π

/-- Non-instance: with `Z^fin = 1` and `π` not injective, `G^fin = G̃ → G` is not injective.
Catalogue: rt-con-intermediate-isogenies-t-fin-g-fin. -/
theorem intermediateIsogeny_bot_not_injective (hπ : ¬ Function.Injective π) :
    ¬ Function.Injective (π.intermediateIsogeny ⊥ bot_le) := by
  intro hinj
  refine hπ fun a b hab ↦ ?_
  have := hinj (a₁ := (a : E ⧸ (⊥ : Subgroup E))) (a₂ := b) (by
    simp only [MonoidHom.intermediateIsogeny, QuotientGroup.lift_mk, hab])
  rw [QuotientGroup.eq, Subgroup.mem_bot, inv_mul_eq_one] at this
  exact this

end Isogeny

end HitchinSpectrumSanity
