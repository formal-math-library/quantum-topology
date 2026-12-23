import Canon.Algebra.Lie.LanglandsDual.Basic
import Canon.AlgebraicGeometry.Group.Reductive.Pinning
import Canon.RepresentationTheory.Hecke.Affine
import Canon.RepresentationTheory.Modular.Koszul.MixedDerived
import Canon.RepresentationTheory.Soergel.Hodge
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Topology.LocallyClosed
import Mathlib.Topology.Sets.Opens

universe v₁ u₁ u

noncomputable section

open CategoryTheory MonoidalCategory Module TensorProduct Opposite LaurentPolynomial

namespace HopfAlgebra.SplitReductiveGroup.Pinning

variable {K : Type*} [CommRing K] {H' : Type*} [CommRing H'] [HopfAlgebra K H']
  {ι' X' Y' : Type*} [Finite ι'] [AddCommGroup X'] [AddCommGroup Y'] [Module.Finite ℤ X']
  [Module.Finite ℤ Y'] {Gv : SplitReductiveGroup K H' ι' X' Y'} (pv : Gv.Pinning)

/-- For the root datum `P` of `(G, T)`, the base `b` of the Borel `B ⊇ T`, and the identification
`e` of the root datum of `G^∨` with `P.flip` (`X^*(T^∨) = X_*(T)`; `P.IsLanglandsDual Gv.rootDatum`
is `⟨e⟩`): the Borel `B^∨` of the pinning `pv` is the one whose roots are the coroots of `B`, i.e.
`e` carries the simple roots of `pv` onto the simple coroots of `b` (the base `b.flip`).
See more: AMRW, *Koszul duality for Kac–Moody groups and characters of tilting modules*, §3.6,
unnumbered (proof of Lemma 3.10).
Catalogue: rt-con-langlands-dual-group. -/
def IsDualBorel {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
    (e : RootPairing.Equiv Gv.rootDatum P.flip) (b : P.Base) : Prop :=
  ∀ i, i ∈ pv.base.support ↔ e.indexEquiv i ∈ b.flip.support

/-- The roots of `B^∨ ⊇ T^∨`, the Borel of the pinning `pv`: the positive roots of `pv.base`.
See more: AMRW, *Koszul duality for Kac–Moody groups and characters of tilting modules*, §3.6,
unnumbered (proof of Lemma 3.10).
Catalogue: rt-con-langlands-dual-group. -/
def borelRoots : Set ι' := {i | pv.base.IsPos i}

/-- The roots of the minimal parabolic `P_s^∨ = ⟨B^∨, U_{-α_s}⟩` for a simple root `s` of `pv`:
the roots of `B^∨` and `-α_s` (`-α_s = α` at `reflectionPerm s s`).
See more: AMRW, *Koszul duality for Kac–Moody groups and characters of tilting modules*, §3.6,
unnumbered (proof of Lemma 3.10).
Catalogue: rt-con-langlands-dual-group. -/
def parabolicRoots (s : pv.base.support) : Set ι' :=
  insert (Gv.rootDatum.reflectionPerm s s) pv.borelRoots

end HopfAlgebra.SplitReductiveGroup.Pinning

namespace CategoryTheory.MonoidalCategory

variable {C : Type*} [Category C] [MonoidalCategory C] [HasShift C ℤ] {S : Type*}

/-- `E_u^∨ = E_{s₁}^∨ ⋆ ⋯ ⋆ E_{s_r}^∨` in `D^b(B^∨\G^∨/B^∨, k)` (convolution `⋆`), `E_s^∨ =
k_{B^∨\P_s^∨}{1}`, `{1} = [1]`, `E s = k_{B^∨\P_s^∨}`; `E_∅^∨ = 𝟙` (`k` on `B^∨\B^∨`).
See more: AMRW, *Koszul duality for Kac–Moody groups and characters of tilting modules*, §3.6,
unnumbered (proof of Lemma 3.10).
Catalogue: rt-con-langlands-dual-group. -/
def bottSamelsonComplex (E : S → C) : List S → C
  | [] => 𝟙_ C
  | [s] => (E s)⟦(1 : ℤ)⟧
  | s :: u => (E s)⟦(1 : ℤ)⟧ ⊗ bottSamelsonComplex E u

end CategoryTheory.MonoidalCategory

namespace CoxeterMatrix.Realization

variable {B : Type*} {M : CoxeterMatrix B} {k : Type*} {h : Type*} [CommRing k]
  [AddCommGroup h] [Module k h] [Module.Free k h] [Module.Finite k h] (P : M.Realization k h)
  {W : Type*} [Group W] (cs : CoxeterSystem M W)

local notation "𝓡" => SymmetricAlgebra k (Dual k h)

/-- `m_w = m_{s₁} ⊗_R ⋯ ⊗_R m_{s_n} : B_w → R`, `f₀ ⊗ ⋯ ⊗ f_n ↦ f₀ ⋯ f_n` (ungraded: `R⟨ℓ(w)⟩`).
See more: AMRW, *Koszul duality for Kac–Moody groups and characters of tilting modules*, §4.3,
unnumbered (equation (4.5)).
Catalogue: rt-con-canonical-bimodule-morphism-j-s-t-normalized-top-degree. -/
def bottSamelsonMul (w : List B) : P.BottSamelson cs w →+* 𝓡 :=
  Ideal.Quotient.lift (P.bottSamelsonIdeal cs w)
    (PiTensorProduct.liftAlgHom (MultilinearMap.mkPiAlgebra k (Fin (w.length + 1)) 𝓡)
      (by rw [MultilinearMap.mkPiAlgebra_apply]; exact Finset.prod_const_one)
      (fun x y ↦ by
        rw [MultilinearMap.mkPiAlgebra_apply, MultilinearMap.mkPiAlgebra_apply,
          MultilinearMap.mkPiAlgebra_apply]
        exact Finset.prod_mul_distrib)).toRingHom
    (fun a ha ↦ (Ideal.span_le (I := RingHom.ker _)).mpr (by
      rintro x ⟨i, f, -, rfl⟩
      simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, PiTensorProduct.liftAlgHom_apply, PiTensorProduct.singleAlgHom_apply,
        PiTensorProduct.lift.tprod, MultilinearMap.mkPiAlgebra_apply,
        MonoidHom.mulSingle_apply, Fintype.prod_pi_mulSingle', sub_self]) ha)

/-- `B_w` as an object of `R`-Bim in `Bimodule`'s convention: an `R ⊗[k] Rᵐᵒᵖ`-module, the
action of `f ⊗ op g` being that of `f ⊗ g` (`R` is commutative). Grading shifts are not carried.
See more: AMRW, *Koszul duality for Kac–Moody groups and characters of tilting modules*, §4.3,
unnumbered (equation (4.5)).
Catalogue: rt-con-canonical-bimodule-morphism-j-s-t-normalized-top-degree. -/
def bottSamelsonBimod (w : List B) : ModuleCat (𝓡 ⊗[k] 𝓡ᵐᵒᵖ) :=
  letI : Module (𝓡 ⊗[k] 𝓡ᵐᵒᵖ) (P.BottSamelson cs w) := Module.compHom _
    (Algebra.TensorProduct.map (AlgHom.id k 𝓡)
      (AlgEquiv.toOpposite k 𝓡).symm.toAlgHom).toRingHom
  ModuleCat.of _ (P.BottSamelson cs w)

/-- For `s, t ∈ S`, `m_st < ∞`, `ŝ = (s, t, …)`, `t̂ = (t, s, …)` of length `m_st`, a grading `𝒜`
of `R` and gradings `gs`, `gt` of the bimodules `B_ŝ`, `B_t̂` compatible with it: `j : B_ŝ → B_t̂`
is `j_{s,t}` when `j` has degree `0` (`j(B_ŝ)ᵢ ⊆ (B_t̂)ᵢ`) and
`(m_t̂ ∘ j) ⊗_R id_k = m_ŝ ⊗_R id_k`, i.e. `ε(m_t̂(j b)) = ε(m_ŝ(b))` for all `b` (`ε : R → k`);
on degree-`0` maps this is acting as the identity in the top degree `m_st`.
See more: AMRW, *Koszul duality for Kac–Moody groups and characters of tilting modules*, §4.3,
unnumbered (equation (4.5)).
Catalogue: rt-con-canonical-bimodule-morphism-j-s-t-normalized-top-degree. -/
def IsTopDegreeNormalized (s t : B) (_hst : M s t ≠ 0) (𝒜 : ℤ → Submodule k 𝓡)
    [GradedAlgebra 𝒜]
    (gs : ℤ → AddSubgroup (P.bottSamelsonBimod cs
      (CoxeterSystem.alternatingWord t s (M s t)).reverse))
    (gt : ℤ → AddSubgroup (P.bottSamelsonBimod cs
      (CoxeterSystem.alternatingWord s t (M s t)).reverse))
    (_hs : Bimodule.IsGrading 𝒜 _ gs) (_ht : Bimodule.IsGrading 𝒜 _ gt)
    (j : P.BottSamelson cs (CoxeterSystem.alternatingWord t s (M s t)).reverse →ₗ[𝓡 ⊗[k] 𝓡]
      P.BottSamelson cs (CoxeterSystem.alternatingWord s t (M s t)).reverse) : Prop :=
  (∀ (i : ℤ) (b : P.BottSamelson cs (CoxeterSystem.alternatingWord t s (M s t)).reverse),
      b ∈ gs i → j b ∈ gt i) ∧
    ∀ b, SymmetricAlgebra.algebraMapInv (P.bottSamelsonMul cs _ (j b)) =
      SymmetricAlgebra.algebraMapInv (P.bottSamelsonMul cs _ b)

end CoxeterMatrix.Realization

namespace CategoryTheory

variable {A B : Type*} [Category A] [Preadditive A] [Category B] [Preadditive B]

/-- A functor `f : A ⥤ B` (the pullback along an open embedding) is compatible with the
free-monodromic data `(κ_A, H_A)` and `(κ_B, H_B)`: additive, `f(κ_A) = κ_B f`, and `f` maps
`H_A n` into `H_B n`.
See more: AMRW, *Koszul duality for Kac–Moody groups and characters of tilting modules*, §4.2.4,
unnumbered.
Catalogue: rt-con-free-monodromic-category-attached-x-x-w-restriction-functor-. -/
structure Functor.IsFreeMonodromicPullback (f : A ⥤ B) (κA : 𝟭 A ⟶ 𝟭 A) (κB : 𝟭 B ⟶ 𝟭 B)
    (HA : ℤ → ∀ X Y : A, AddSubgroup (X ⟶ Y)) (HB : ℤ → ∀ X Y : B, AddSubgroup (X ⟶ Y)) :
    Prop where
  /-- `f` is additive. -/
  additive : f.Additive
  /-- `f` commutes with the curvature. -/
  map_κ : ∀ X, f.map (κA.app X) = κB.app (f.obj X)
  /-- `f` preserves the bidegree-`(1,0)` subgroups. -/
  map_mem : ∀ n X Y (g : X ⟶ Y), g ∈ HA n X Y → f.map g ∈ HB n (f.obj X) (f.obj Y)

variable {f : A ⥤ B} {κA : 𝟭 A ⟶ 𝟭 A} {κB : 𝟭 B ⟶ 𝟭 B}
  {HA : ℤ → ∀ X Y : A, AddSubgroup (X ⟶ Y)} {HB : ℤ → ∀ X Y : B, AddSubgroup (X ⟶ Y)}

/-- The free-monodromic complex `(f F^i, f δ^{ij})` over `B` of a complex `(F, δ)` over `A`.
See more: AMRW, *Koszul duality for Kac–Moody groups and characters of tilting modules*, §4.2.4,
unnumbered.
Catalogue: rt-con-free-monodromic-category-attached-x-x-w-restriction-functor-. -/
def FreeMonodromicComplex.map (hf : f.IsFreeMonodromicPullback κA κB HA HB)
    (c : FreeMonodromicComplex A κA HA) : FreeMonodromicComplex B κB HB :=
  haveI := hf.additive
  { X := fun i ↦ f.obj (c.X i)
    lo := c.lo
    hi := c.hi
    isZero_X := fun i hi ↦ f.map_isZero (c.isZero_X i hi)
    δ := fun i j ↦ f.map (c.δ i j)
    δ_mem := fun i j ↦ hf.map_mem _ _ _ _ (c.δ_mem i j)
    δ_comp_δ := fun i k ↦ by
      simp_rw [← Functor.map_comp, ← Functor.map_sum, c.δ_comp_δ i k]
      split_ifs with h
      · subst h
        rw [Functor.map_neg, Functor.map_comp, hf.map_κ, eqToHom_refl, eqToHom_refl,
          Functor.map_id]
        rfl
      · exact f.map_zero _ _ }

end CategoryTheory

/-- `X ∖ ∂X_w = coborder X_w` for a locally closed cell `X_w`, `∂X_w = X̄_w ∖ X_w`.
See more: AMRW, *Koszul duality for Kac–Moody groups and characters of tilting modules*, §4.2.4,
unnumbered.
Catalogue: rt-con-free-monodromic-category-attached-x-x-w-restriction-functor-. -/
def IsLocallyClosed.coborderOpens {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsLocallyClosed s) : TopologicalSpace.Opens X :=
  ⟨coborder s, hs.isOpen_coborder⟩

namespace CategoryTheory.FreeMonodromic

variable {X : Type u} [TopologicalSpace X]
  (F : Pseudofunctor (LocallyDiscrete (TopologicalSpace.Opens X)ᵒᵖ) Cat.{v₁, u₁})
  [∀ V, Preadditive (F.obj V)] (κ : ∀ V, 𝟭 (F.obj V) ⟶ 𝟭 (F.obj V))
  (H : ∀ V, ℤ → ∀ A B : F.obj V, AddSubgroup (A ⟶ B))
  {Xw : Set X} (hw : IsLocallyClosed Xw)

/-- `D^mix_w(U)^G(U, Z')`: the free-monodromic complexes (`FreeMonodromicComplex`, AMRW §2.3)
over `F(X ∖ ∂X_w)` (`F(V)` standing for `D^b_B(V, Z')`, with curvature `κ V` and degree subgroups
`H V`). `FreeMonodromicComplex` has no morphisms, so this is the type of objects.
See more: AMRW, *Koszul duality for Kac–Moody groups and characters of tilting modules*, §4.2.4,
unnumbered.
Catalogue: rt-con-free-monodromic-category-attached-x-x-w-restriction-functor-. -/
abbrev cellCategory : Type _ :=
  FreeMonodromicComplex (F.obj ⟨op hw.coborderOpens⟩) (κ _) (H _)

/-- The restriction functor `q^w` from `D^mix(U)^G(U, Z')` to the cell category attached to
`w`: pullback along the open embedding `X ∖ ∂X_w ↪ X`, for pullbacks `F(g)` compatible with `κ`
and `H` (`hF`).
See more: AMRW, *Koszul duality for Kac–Moody groups and characters of tilting modules*, §4.2.4,
unnumbered.
Catalogue: rt-con-free-monodromic-category-attached-x-x-w-restriction-functor-. -/
def restriction (hF : ∀ {U V} (g : U ⟶ V),
      (F.map g).toFunctor.IsFreeMonodromicPullback (κ U) (κ V) (H U) (H V))
    (c : FreeMonodromicComplex (F.obj ⟨op ⊤⟩) (κ _) (H _)) : cellCategory F κ H hw :=
  c.map (hF (homOfLE (le_top : hw.coborderOpens ≤ ⊤)).op.toLoc)

end CategoryTheory.FreeMonodromic

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (Sf : Set B)

/-- The standard basis element `N_1` of the antispherical module (`1 ∈ ᶠW`).
See more: AMRW, *Koszul duality for Kac–Moody groups and characters of tilting modules*, §7.3,
unnumbered (prose).
Catalogue: rt-not-antispherical-kazhdan-lusztig-polynomial. -/
def antisphericalOne : cs.minRightCosetReps Sf :=
  ⟨1, fun _ _ ↦ by rw [cs.length_one]; exact Nat.zero_le _⟩

open Classical in
/-- The right action of the generator `h_s` on the antispherical module `sgn ⊗_{H_f} H`, free on
`N_y`, `y ∈ ᶠW` (`ᶠW →₀ ℤ[v, v⁻¹]`): `N_y h_s = N_{ys}` if `ys ∈ ᶠW`, `ys > y`;
`N_y h_s = N_{ys} + (v⁻¹ − v) N_y` if `ys ∈ ᶠW`, `ys < y`; `N_y h_s = −v N_y` if `ys ∉ ᶠW`
(`sgn : h_s ↦ −v`, Soergel's normalisation `h_s² = 1 + (v⁻¹ − v) h_s` of `heckeOperator`).
See more: AMRW, *Koszul duality for Kac–Moody groups and characters of tilting modules*, §7.3,
unnumbered (prose).
Catalogue: rt-not-antispherical-kazhdan-lusztig-polynomial. -/
def antisphericalOperator (i : B) :
    Module.End ℤ[T;T⁻¹] (cs.minRightCosetReps Sf →₀ ℤ[T;T⁻¹]) :=
  Finsupp.linearCombination ℤ[T;T⁻¹] fun y ↦
    if h : (y : W) * cs.simple i ∈ cs.minRightCosetReps Sf then
      if cs.IsRightDescent y i then
        Finsupp.single ⟨_, h⟩ 1 + (T (-1) - T 1 : ℤ[T;T⁻¹]) • Finsupp.single y 1
      else Finsupp.single ⟨_, h⟩ 1
    else (-T 1 : ℤ[T;T⁻¹]) • Finsupp.single y 1

/-- The bar involution of the antispherical module, induced by the bar involution of `H`
(`HeckeBarInvolution`): additive, semilinear for `v ↦ v⁻¹`, `N̄_1 = N_1`, and
`(m h_s)‾ = m̄ h_s⁻¹` with `h_s⁻¹ = h_s + (v − v⁻¹)`. Existence is a result; the laws determine
it, since `N_1` generates the module under the `h_s`.
See more: AMRW, *Koszul duality for Kac–Moody groups and characters of tilting modules*, §7.3,
unnumbered (prose).
Catalogue: rt-not-antispherical-kazhdan-lusztig-polynomial. -/
structure AntisphericalBarInvolution where
  /-- The involution `m ↦ m̄`. -/
  toAddMonoidHom : (cs.minRightCosetReps Sf →₀ ℤ[T;T⁻¹]) →+ (cs.minRightCosetReps Sf →₀ ℤ[T;T⁻¹])
  /-- `(a m)‾ = ā m̄` for `a ∈ ℤ[v, v⁻¹]`, `v̄ = v⁻¹`. -/
  map_smul' (a : ℤ[T;T⁻¹]) (m) : toAddMonoidHom (a • m) = invert a • toAddMonoidHom m
  /-- `N̄_1 = N_1`. -/
  map_one' : toAddMonoidHom (Finsupp.single (cs.antisphericalOne Sf) 1) =
    Finsupp.single (cs.antisphericalOne Sf) 1
  /-- `(m h_s)‾ = m̄ h_s⁻¹ = m̄ h_s + (v − v⁻¹) m̄`. -/
  map_operator' (i : B) (m) : toAddMonoidHom (cs.antisphericalOperator Sf i m) =
    cs.antisphericalOperator Sf i (toAddMonoidHom m) + (T 1 - T (-1) : ℤ[T;T⁻¹]) •
      toAddMonoidHom m

end CoxeterSystem
