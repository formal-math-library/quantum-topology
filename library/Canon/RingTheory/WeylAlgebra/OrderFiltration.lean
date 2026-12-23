import Canon.RingTheory.WeylAlgebra.Basic
import Canon.RingTheory.Derivation.DifferentialOperator
import Canon.AlgebraicGeometry.Variety.Support
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.CategoryTheory.Sites.SheafHom
import Mathlib.CategoryTheory.Subfunctor.Basic
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.RingTheory.TwoSidedIdeal.Basic

noncomputable section

open CategoryTheory Opposite

universe u

namespace Algebra

variable (k A : Type*) [CommRing k] [CommRing A] [Algebra k A]

/-- `Diff_k(A)`: the `k`-linear endomorphisms of `A` of finite order, a `k`-subalgebra of
`End_k(A)`; for `A = k[X₁, …, X_n]` (`MvPolynomial (Fin n) k`) this is the algebra `D(n)` of
all differential operators on `kⁿ` (the `n`-th Weyl algebra in characteristic zero).
See more: Miličić, *Lectures on algebraic theory of D-modules*, p. 20, prose.
See more: Frenkel, *Langlands correspondence for loop groups*, §5.2.2, unnumbered, prose.
See more: Frenkel, *Langlands correspondence for loop groups*, §5.3.3, p. 139, formula (5.3-3),
only for finitely many variables in characteristic zero: Frenkel's `A_𝔤` on infinitely many
generators is the presented `WeylAlgebra` (`Canon.RingTheory.WeylAlgebra.Basic`), strictly smaller
than `Diff_k(k[y_σ])` for infinite `σ` (which contains the Euler operator `Σ_i y_i ∂_i`).
Catalogue: rt-def-weyl-algebra. -/
def differentialOperators : Subalgebra k (Module.End k A) where
  carrier := {T | ∃ n, T ∈ diffOpOfOrderLE k A n}
  mul_mem' := fun ⟨m, hS⟩ ⟨n, hT⟩ => ⟨m + n,
    SetLike.GradedMul.mul_mem (A := fun n => (diffOpOfOrderLE k A n).toAddSubgroup) hS hT⟩
  add_mem' := fun {S T} ⟨m, hS⟩ ⟨n, hT⟩ => by
    have hmono : Monotone fun n => (diffOpOfOrderLE k A n).toAddSubgroup := IsFiltration.mono
    exact ⟨max m n, add_mem (hmono (le_max_left m n) hS) (hmono (le_max_right m n) hT)⟩
  algebraMap_mem' c := ⟨0, by
    rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ c
      (SetLike.GradedOne.one_mem (A := fun n => (diffOpOfOrderLE k A n).toAddSubgroup))⟩

/-- The order filtration: `F_p Diff_k(A) = 0` for `p < 0` and, for `p ≥ 0`, the operators of
order `≤ p`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, p. 19, prose.
Catalogue: rt-con-order-filtration. -/
def orderFiltration : ℤ → Submodule k (differentialOperators k A)
  | .ofNat n => (diffOpOfOrderLE k A n).comap (differentialOperators k A).val.toLinearMap
  | .negSucc _ => ⊥

end Algebra

open Algebra

namespace Ideal

variable (k : Type*) {A : Type*} [CommRing k] [CommRing A] [Algebra k A] (I : Ideal A)

/-- The subalgebra `𝒜 ⊆ Diff_k(A)` of the differential operators `T` with `T(I) ⊆ I` (as a
subalgebra of `End_k(A)` contained in `Diff_k(A)`); for `A = k[X₁, …, X_n]` and `I = I(X)` the
vanishing ideal of a closed `X ⊆ kⁿ`, the source's `A`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §1, unnumbered (p. 55).
Catalogue: rt-def-subalgebra-operators-preserving-vanishing-ideal. -/
def diffOpStabilizer : Subalgebra k (Module.End k A) where
  carrier := {T | T ∈ differentialOperators k A ∧ ∀ f ∈ I, T f ∈ I}
  mul_mem' hS hT := ⟨mul_mem hS.1 hT.1, fun f hf => hS.2 _ (hT.2 f hf)⟩
  add_mem' hS hT := ⟨add_mem hS.1 hT.1, fun f hf => I.add_mem (hS.2 f hf) (hT.2 f hf)⟩
  algebraMap_mem' c := ⟨(differentialOperators k A).algebraMap_mem c, fun f hf => by
    rw [Module.algebraMap_end_apply]; exact I.smul_of_tower_mem c hf⟩

/-- The order filtration of `𝒜` inherited from `Diff_k(A)`: `F_p 𝒜 = 𝒜 ∩ F_p Diff_k(A)`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §1, unnumbered (p. 55).
Catalogue: rt-def-subalgebra-operators-preserving-vanishing-ideal. -/
def diffOpStabilizerFiltration (p : ℤ) : Submodule k (diffOpStabilizer k I) :=
  (orderFiltration k A p).comap
    (Subalgebra.inclusion (fun _ hT => hT.1 : diffOpStabilizer k I ≤ _)).toLinearMap

/-- The two-sided ideal `J(X) = {T ∈ 𝒜 | T(A) ⊆ I}` of `𝒜` (every such `T` preserves `I`).
See more: Miličić, *Lectures on algebraic theory of D-modules*, §1, unnumbered (p. 56).
Catalogue: rt-def-two-sided-ideal-j. -/
def diffOpVanishing : TwoSidedIdeal (diffOpStabilizer k I) :=
  .mk' {T | ∀ f, T.1 f ∈ I} (fun _ => I.zero_mem) (fun hx hy f => I.add_mem (hx f) (hy f))
    (fun hx f => I.neg_mem (hx f)) (fun {x _} hy f => x.2.2 _ (hy f)) (fun hx _ => hx _)

/-- `φ : 𝒜 → End_k(A/I)`, `φ(T)(r f) = r (T f)` for the restriction `r : A → A/I`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §1, unnumbered (p. 56).
Catalogue: rt-def-quotient-ring-d-j-induced-morphism. -/
def diffOpReduction : diffOpStabilizer k I →ₐ[k] Module.End k (A ⧸ I) where
  toFun T := (Submodule.Quotient.restrictScalarsEquiv k I).conj
    ((I.restrictScalars k).mapQ (I.restrictScalars k) T.1 T.2.2)
  map_one' := LinearMap.ext fun x => Submodule.Quotient.induction_on I x fun _ => rfl
  map_mul' _ _ := LinearMap.ext fun x => Submodule.Quotient.induction_on I x fun _ => rfl
  map_zero' := LinearMap.ext fun x => Submodule.Quotient.induction_on I x fun _ => rfl
  map_add' _ _ := LinearMap.ext fun x => Submodule.Quotient.induction_on I x fun _ => rfl
  commutes' _ := LinearMap.ext fun x => Submodule.Quotient.induction_on I x fun _ => rfl

/-- `D = 𝒜 / J(X)`, the quotient ring of `𝒜` by the two-sided ideal `J(X)`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §1, unnumbered (p. 56).
Catalogue: rt-def-quotient-ring-d-j-induced-morphism. -/
abbrev diffOpQuotient : Type _ := (diffOpVanishing k I).ringCon.Quotient

/-- The quotient filtration `D_p = image of F_p 𝒜` of `D = 𝒜 / J(X)`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §1, unnumbered (p. 56).
Catalogue: rt-def-quotient-ring-d-j-induced-morphism. -/
def diffOpQuotientFiltration (p : ℤ) : Submodule k (diffOpQuotient k I) :=
  (diffOpStabilizerFiltration k I p).map ((diffOpVanishing k I).ringCon.mkₐ k).toLinearMap

/-- `Φ : D = 𝒜 / J(X) → D(X) = Diff_k(A/I)` induced by `φ` (it preserves orders, kills `J`).
See more: Miličić, *Lectures on algebraic theory of D-modules*, §1, unnumbered (p. 56).
Catalogue: rt-def-quotient-ring-d-j-induced-morphism. -/
def diffOpQuotientHom : diffOpQuotient k I →ₐ[k] differentialOperators k (A ⧸ I) :=
  have hb (T : diffOpStabilizer k I) (b : A) : ∀ f ∈ I, mulCommutator k A b T.1 f ∈ I :=
    fun f hf => I.sub_mem (T.2.2 _ (I.mul_mem_left b hf)) (I.mul_mem_left b (T.2.2 f hf))
  have hcomm (T : diffOpStabilizer k I) (b : A) :
      mulCommutator k (A ⧸ I) (Ideal.Quotient.mk I b) (diffOpReduction k I T) =
        (Submodule.Quotient.restrictScalarsEquiv k I).conj
          ((I.restrictScalars k).mapQ (I.restrictScalars k) _ (hb T b)) :=
    LinearMap.ext fun x => Submodule.Quotient.induction_on I x fun _ => rfl
  have hord (n : ℕ) : ∀ T : diffOpStabilizer k I, T.1 ∈ diffOpOfOrderLE k A n →
      diffOpReduction k I T ∈ diffOpOfOrderLE k (A ⧸ I) n := by
    induction n with
    | zero =>
      refine fun T hT => Submodule.mem_iInf _ |>.2 fun y => ?_
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [LinearMap.mem_ker, hcomm T b]
      exact LinearMap.ext fun x => Submodule.Quotient.induction_on I x fun a => by
        simp only [LinearMap.mem_ker.1 (Submodule.mem_iInf _ |>.1 hT b), Submodule.mapQ_zero,
          map_zero, Quotient.mk_eq_mk, LinearMap.zero_apply]
    | succ n ih =>
      refine fun T hT => Submodule.mem_iInf _ |>.2 fun y => ?_
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hT' := Submodule.mem_iInf _ |>.1 hT b
      rw [Submodule.mem_comap, hcomm T b]; exact ih ⟨_, ⟨n, hT'⟩, hb T b⟩ hT'
  RingCon.liftₐ _ ((diffOpReduction k I).codRestrict _ fun T =>
      T.2.1.elim fun _ h => show ∃ m, _ from ⟨_, hord _ T h⟩)
    fun x y h => (RingCon.ker_apply _).2 <| Subtype.ext <| by
      change diffOpReduction k I x = diffOpReduction k I y
      rw [← sub_eq_zero, ← map_sub]
      refine LinearMap.ext fun z => Submodule.Quotient.induction_on I z fun a => ?_
      exact Ideal.Quotient.eq_zero_iff_mem.2 (by
        simpa only [AddSubgroupClass.coe_sub, Equiv.refl_symm, Equiv.refl_apply,
          LinearMap.sub_apply, ZeroMemClass.coe_zero, sub_zero] using
          (TwoSidedIdeal.rel_iff _ x y).1 h a)

end Ideal

namespace AddMonoidHom

variable {S M N : Type*} [CommRing S] [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]

/-- The commutator `[T, a] = T ∘ a − a ∘ T` of an additive map `T : M → N` with the action of a
scalar `a`, additive in `T`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §1, unnumbered, prose (p. 97).
Catalogue: rt-def-differential-operator-between-sheaves. -/
def smulCommutator (a : S) : (M →+ N) →+ (M →+ N) where
  toFun T := T.comp (DistribSMul.toAddMonoidHom M a) -
    (DistribSMul.toAddMonoidHom N a).comp T
  map_zero' := by ext; simp only [zero_comp, comp_zero, sub_self, zero_apply]
  map_add' _ _ := by ext; simp only [coe_comp, sub_apply, add_apply, Function.comp_apply,
    DistribSMul.toAddMonoidHom_apply, smul_add]; abel

/-- The iterated commutator `[⋯[[T, a₀], a₁], ⋯, a_{n-1}]`; the identity for `n = 0`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §1, unnumbered, prose (p. 97).
Catalogue: rt-def-differential-operator-between-sheaves. -/
def iteratedSmulCommutator : {n : ℕ} → (Fin n → S) → (M →+ N) →+ (M →+ N)
  | 0, _ => AddMonoidHom.id _
  | _ + 1, a => (iteratedSmulCommutator (Fin.tail a)).comp (smulCommutator (a 0))

end AddMonoidHom

namespace AlgebraicGeometry.Scheme.Modules

variable {k : Type u} [CommRing k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) {V W : X.Modules}

/-- A differential morphism `T : V → W` of order `≤ n` of `𝒪_X`-modules over `f : X → Spec k`:
a morphism of the underlying sheaves of abelian groups which is `k`-linear (commutes with the
constants `k → Γ(X, U)` given by `f`) such that, for every open `U` and `f₀, …, f_n ∈ 𝒪_X(U)`,
`[⋯[T, f₀], ⋯, f_n]` vanishes on `V(U)`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §1, unnumbered, prose (p. 97).
Catalogue: rt-def-differential-operator-between-sheaves. -/
def IsDifferentialMorphismOfOrderLE (n : ℕ) (T : V.presheaf ⟶ W.presheaf) : Prop :=
  (∀ (U : X.Opens) (c : k) (v : Γ(V, U)),
    let κ : Γ(X, U) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.presheaf.map (homOfLE le_top).op).hom c
    (T.app (op U)).hom (κ • v) = κ • (T.app (op U)).hom v) ∧
  ∀ (U : X.Opens) (a : Fin (n + 1) → Γ(X, U)),
    AddMonoidHom.iteratedSmulCommutator a (T.app (op U)).hom = 0

/-- `F_p Diff(V, W)`: zero for `p < 0`, the differential morphisms of order `≤ p` for `p ≥ 0`,
an additive subgroup of the morphisms `V → W` of abelian presheaves.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §1, unnumbered, prose (p. 97).
Catalogue: rt-def-differential-operator-between-sheaves. -/
def differentialMorphismFiltration (V W : X.Modules) : ℤ → AddSubgroup (V.presheaf ⟶ W.presheaf)
  | .ofNat n =>
    { carrier := {T | IsDifferentialMorphismOfOrderLE f n T}
      zero_mem' := ⟨fun _ _ _ => (smul_zero _).symm, fun _ _ => map_zero _⟩
      add_mem' := fun {S T} hS hT => by
        have h (U : X.Opens) : ((S + T).app (op U)).hom = (S.app (op U)).hom + (T.app (op U)).hom :=
          rfl
        exact ⟨fun U c v => by simp only [h, AddMonoidHom.add_apply, hS.1 U c v, hT.1 U c v,
          smul_add], fun U a => by simp only [h, map_add, hS.2 U a, hT.2 U a, add_zero]⟩
      neg_mem' := fun {T} hT => by
        have h (U : X.Opens) : ((-T).app (op U)).hom = -(T.app (op U)).hom := rfl
        exact ⟨fun U c v => by simp only [h, AddMonoidHom.neg_apply, hT.1 U c v, smul_neg],
          fun U a => by simp only [h, map_neg, hT.2 U a, neg_zero]⟩ }
  | .negSucc _ => ⊥

/-- `Diff(V, W) = ⋃_p F_p Diff(V, W)`: the differential morphisms `V → W` (of some finite order),
the supremum of the additive subgroups `F_p Diff(V, W)`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §1, unnumbered, prose (p. 97).
Catalogue: rt-def-differential-operator-between-sheaves. -/
def differentialMorphisms (V W : X.Modules) : AddSubgroup (V.presheaf ⟶ W.presheaf) :=
  ⨆ p, differentialMorphismFiltration f V W p

/-- The sheaf version `𝒟iff(V, W)` of `Diff(V, W)`, `U ↦ Diff(V|_U, W|_U)`: the subfunctor of
Mathlib's `presheafHom V.presheaf W.presheaf` (sections over `U`: morphisms of the restrictions of
the abelian presheaves to `Over U`) of the sections that, for some `n`, are `k`-linear and killed
by every `(n+1)`-fold iterated commutator `[⋯[T, f₀], ⋯, f_n]` on every open `U' ≤ U`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §1, unnumbered, prose (p. 97).
Catalogue: rt-def-differential-operator-between-sheaves. -/
def differentialMorphismSheaf (V W : X.Modules) :
    Subfunctor (presheafHom V.presheaf W.presheaf) where
  obj U := {s | ∃ n : ℕ, ∀ U' : Over U.unop,
    let t : Γ(V, U'.left) →+ Γ(W, U'.left) := (s.app (op U')).hom
    (∀ (c : k) (v : Γ(V, U'.left)),
      let κ : Γ(X, U'.left) :=
        ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.presheaf.map (homOfLE le_top).op).hom c
      t (κ • v) = κ • t v) ∧
    ∀ a : Fin (n + 1) → Γ(X, U'.left), AddMonoidHom.iteratedSmulCommutator a t = 0}
  map i _ := fun ⟨n, h⟩ => ⟨n, fun U'' => h ((Over.map i.unop).obj U'')⟩

end AlgebraicGeometry.Scheme.Modules
