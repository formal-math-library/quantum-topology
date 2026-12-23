import Canon.RepresentationTheory.GeometricLanglands.Foundations.DGCategory
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.CategoryTheory.Localization.Construction
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic

universe u v

open CategoryTheory Limits

namespace Module

variable {k : Type*} [CommRing k] {A : Type*} [CommRing A] [Algebra k A] {M N L : Type*}
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [AddCommGroup L] [Module A L]

/-- The commutator `[P, a] = P ∘ a − a ∘ P` of an additive map with multiplication by `a ∈ A`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.2.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
def adSMul (a : A) : (M →+ N) →+ (M →+ N) where
  toFun P := P.comp (DistribSMul.toAddMonoidHom M a) - (DistribSMul.toAddMonoidHom N a).comp P
  map_zero' := by
    ext
    simp only [AddMonoidHom.zero_comp, AddMonoidHom.comp_zero, sub_self, AddMonoidHom.zero_apply]
  map_add' P Q := by
    ext
    simp only [AddMonoidHom.sub_apply, AddMonoidHom.coe_comp, Function.comp_apply,
      DistribSMul.toAddMonoidHom_apply, AddMonoidHom.add_apply, smul_add]
    abel

variable (A M N) in
/-- The additive maps of order `≤ n`: order `≤ 0` means `A`-linear, order `≤ n + 1` means every
commutator `[P, a]` has order `≤ n`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.2.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
def diffOpsOfOrder : ℕ → AddSubgroup (M →+ N)
  | 0 => ⨅ a : A, (adSMul (M := M) (N := N) a).ker
  | n + 1 => ⨅ a : A, (diffOpsOfOrder n).comap (adSMul a)

/-- Definition obligation of `diffOps`: unfolding order `0`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.2.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
lemma mem_diffOpsOfOrder_zero {P : M →+ N} :
    P ∈ diffOpsOfOrder A M N 0 ↔ ∀ a : A, adSMul a P = 0 := by
  simp only [diffOpsOfOrder, AddSubgroup.mem_iInf, AddMonoidHom.mem_ker]

/-- Definition obligation of `diffOps`: unfolding order `n + 1`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.2.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
lemma mem_diffOpsOfOrder_succ {P : M →+ N} (n : ℕ) :
    P ∈ diffOpsOfOrder A M N (n + 1) ↔ ∀ a : A, adSMul a P ∈ diffOpsOfOrder A M N n := by
  simp only [diffOpsOfOrder, AddSubgroup.mem_iInf, AddSubgroup.mem_comap]

/-- Definition obligation of `diffOps`: the orders increase.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.2.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
private lemma diffOpsOfOrder_le_succ : ∀ n, diffOpsOfOrder A M N n ≤ diffOpsOfOrder A M N (n + 1)
  | 0 => fun P hP => (mem_diffOpsOfOrder_succ 0).2 fun a => by
      rw [mem_diffOpsOfOrder_zero.1 hP a]; exact zero_mem _
  | n + 1 => fun _ hP => (mem_diffOpsOfOrder_succ _).2 fun a =>
      diffOpsOfOrder_le_succ n ((mem_diffOpsOfOrder_succ n).1 hP a)

/-- Definition obligation of `DiffOpCat`: `[P ∘ Q, a] = P ∘ [Q, a] + [P, a] ∘ Q`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.2.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
private lemma adSMul_comp (a : A) (P : N →+ L) (Q : M →+ N) :
    adSMul a (P.comp Q) = P.comp (adSMul a Q) + (adSMul a P).comp Q := by
  ext m
  simp only [adSMul, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.sub_apply,
    AddMonoidHom.coe_comp, Function.comp_apply, DistribSMul.toAddMonoidHom_apply,
    AddMonoidHom.comp_sub, AddMonoidHom.sub_comp, AddMonoidHom.add_apply, sub_add_sub_cancel]

/-- Definition obligation of `DiffOpCat`: orders add under composition.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.2.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
private lemma comp_mem_diffOpsOfOrder : ∀ (s m n : ℕ), m + n = s → ∀ {P : N →+ L} {Q : M →+ N},
    P ∈ diffOpsOfOrder A N L m → Q ∈ diffOpsOfOrder A M N n → P.comp Q ∈ diffOpsOfOrder A M L s
  | 0, m, n, h, P, Q, hP, hQ => by
      obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := by omega
      rw [mem_diffOpsOfOrder_zero] at hP hQ ⊢
      intro a; rw [adSMul_comp, hP a, hQ a]
      simp only [AddMonoidHom.comp_zero, AddMonoidHom.zero_comp, add_zero]
  | s + 1, m, n, h, P, Q, hP, hQ => by
      rw [mem_diffOpsOfOrder_succ]; intro a; rw [adSMul_comp]
      refine add_mem ?_ ?_
      · cases n with
        | zero =>
          rw [mem_diffOpsOfOrder_zero.1 hQ a]
          simp only [AddMonoidHom.comp_zero, zero_mem]
        | succ n =>
          have hQ' := (mem_diffOpsOfOrder_succ n).1 hQ a
          exact comp_mem_diffOpsOfOrder s m n (by omega) hP hQ'
      · cases m with
        | zero =>
          rw [mem_diffOpsOfOrder_zero.1 hP a]
          simp only [AddMonoidHom.zero_comp, zero_mem]
        | succ m =>
          have hP' := (mem_diffOpsOfOrder_succ m).1 hP a
          exact comp_mem_diffOpsOfOrder s m n (by omega) hP' hQ

variable (k A M N)

/-- The differential operators `M → N` relative to `k` (EGA IV 16.8): the `k`-linear additive
maps of finite order.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.2.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
def diffOps : AddSubgroup (M →+ N) :=
  (⨅ c : k, (adSMul (M := M) (N := N) (algebraMap k A c)).ker) ⊓ ⨆ n, diffOpsOfOrder A M N n

variable {k A M N}

/-- Definition obligation of `DiffOpCat`: membership in `diffOps`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.2.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
lemma mem_diffOps {P : M →+ N} : P ∈ diffOps k A M N ↔
    (∀ c : k, adSMul (algebraMap k A c) P = 0) ∧ ∃ n, P ∈ diffOpsOfOrder A M N n := by
  rw [diffOps, AddSubgroup.mem_inf, AddSubgroup.mem_iSup_of_directed
    (Monotone.directed_le (monotone_nat_of_le_succ diffOpsOfOrder_le_succ))]
  simp only [AddSubgroup.mem_iInf, AddMonoidHom.mem_ker]

/-- Definition obligation of `DiffOpCat`: `A`-linear maps are differential operators.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.2.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
lemma mem_diffOps_of_order_zero {P : M →+ N} (h : ∀ a : A, adSMul a P = 0) :
    P ∈ diffOps k A M N :=
  mem_diffOps.2 ⟨fun _ => h _, 0, mem_diffOpsOfOrder_zero.2 h⟩

/-- Definition obligation of `DiffOpCat`: differential operators compose.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.2.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
private lemma comp_mem_diffOps {P : N →+ L} {Q : M →+ N} (hP : P ∈ diffOps k A N L)
    (hQ : Q ∈ diffOps k A M N) : P.comp Q ∈ diffOps k A M L := by
  obtain ⟨hP₁, m, hP₂⟩ := mem_diffOps.1 hP
  obtain ⟨hQ₁, n, hQ₂⟩ := mem_diffOps.1 hQ
  exact mem_diffOps.2 ⟨fun c => by
    rw [adSMul_comp, hP₁, hQ₁]
    simp only [AddMonoidHom.comp_zero, AddMonoidHom.zero_comp, add_zero],
    m + n, comp_mem_diffOpsOfOrder _ m n rfl hP₂ hQ₂⟩

end Module

/-- The category of `A`-modules and differential operators (relative to `k`) between them: the
ambient category of BD's Ω-complexes, carrying `D_A = End O` and `D F = Diff(O, F)`. The
Ω-complexes themselves are `DiffOpCat.OmegaComplex` (differentials of order `≤ 1`, `A`-linear
morphisms).
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.2.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
structure DiffOpCat (k : Type v) (A : Type u) [CommRing k] [CommRing A] [Algebra k A] where
  /-- The `A`-module underlying an object. -/
  of ::
  /-- The underlying `A`-module. -/
  module : ModuleCat.{u} A

namespace DiffOpCat

variable (k : Type v) (A : Type u) [CommRing k] [CommRing A] [Algebra k A]

/-- Morphisms are differential operators, composed as maps.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.2.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
instance category : Category.{u} (DiffOpCat k A) where
  Hom M N := ↥(Module.diffOps k A M.module N.module)
  id M := ⟨AddMonoidHom.id _,
    Module.mem_diffOps_of_order_zero fun _ => by
      ext
      simp only [Module.adSMul, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.id_comp,
        AddMonoidHom.comp_id, sub_self, AddMonoidHom.zero_apply]⟩
  comp f g := ⟨g.1.comp f.1, Module.comp_mem_diffOps g.2 f.2⟩
  id_comp _ := Subtype.ext (AddMonoidHom.ext fun _ => rfl)
  comp_id _ := Subtype.ext (AddMonoidHom.ext fun _ => rfl)
  assoc _ _ _ := Subtype.ext (AddMonoidHom.ext fun _ => rfl)

/-- Differential operators are added pointwise.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.2.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
instance preadditive : Preadditive (DiffOpCat k A) where
  homGroup M N := inferInstanceAs (AddCommGroup ↥(Module.diffOps k A M.module N.module))
  add_comp _ _ _ _ _ g := Subtype.ext (AddMonoidHom.ext fun _ => map_add g.1 _ _)
  comp_add _ _ _ _ _ _ := Subtype.ext (AddMonoidHom.ext fun _ => rfl)

variable {k A} in
/-- Morphisms of `DiffOpCat` are exactly the differential operators between the underlying
modules.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.2.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
def homEquiv {M N : DiffOpCat k A} : (M ⟶ N) ≃+ Module.diffOps k A M.module N.module :=
  AddEquiv.refl _

variable {k A} in
/-- Definition obligation of `homEquiv`: morphisms agreeing as maps are equal.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.2.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
@[ext]
lemma hom_ext {M N : DiffOpCat k A} {f g : M ⟶ N}
    (h : ∀ m, (homEquiv f : M.module →+ N.module) m = (homEquiv g : M.module →+ N.module) m) :
    f = g :=
  Subtype.ext (AddMonoidHom.ext h)

/-- `A`-linear maps are the differential operators of order `0`: the functor
`ModuleCat A ⥤ DiffOpCat k A`, the identity on objects.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.2.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
def ofModuleCat : ModuleCat.{u} A ⥤ DiffOpCat k A where
  obj := of
  map f := ⟨f.hom.toAddMonoidHom, Module.mem_diffOps_of_order_zero fun a => by
    ext m
    simp only [Module.adSMul, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.sub_apply,
      AddMonoidHom.coe_comp, LinearMap.toAddMonoidHom_coe, Function.comp_apply,
      DistribSMul.toAddMonoidHom_apply, map_smul, sub_self, AddMonoidHom.zero_apply]⟩

/-- `ofModuleCat` is additive.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.2.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
instance : (ofModuleCat k A).Additive where
  map_add := rfl

/-- The zero module is a zero object of `DiffOpCat k A`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.2.
Catalogue: rt-con-d-derived-category-complexes-smooth-variety. -/
instance : HasZeroObject (DiffOpCat k A) :=
  ((IsZero.iff_id_eq_zero (DiffOpCat.of (k := k) (ModuleCat.of A PUnit))).2
    (Subtype.ext (AddMonoidHom.ext fun _ => Subsingleton.elim _ _))).hasZeroObject

/-- `DiffOpCat k A` has binary biproducts: `M ⊕ N` with its `A`-linear (order-`0`) injections
and projections.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.2.
Catalogue: rt-con-d-derived-category-complexes-smooth-variety. -/
instance : HasBinaryBiproducts (DiffOpCat k A) where
  has_binary_biproduct := fun ⟨M⟩ ⟨N⟩ => HasBinaryBiproduct.mk
    { bicone := (ofModuleCat k A).mapBinaryBicone (BinaryBiproduct.bicone M N)
      isBilimit := isBinaryBilimitOfTotal _ (by
        change (ofModuleCat k A).map (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) =
          𝟙 ((ofModuleCat k A).obj (M ⊞ N))
        rw [biprod.total]; exact (ofModuleCat k A).map_id _) }

variable {k A} in
/-- A morphism of `DiffOpCat` has order `≤ n` (order `≤ 0` means `A`-linear).
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.1.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
def HasOrder (n : ℕ) {M N : DiffOpCat k A} (f : M ⟶ N) : Prop :=
  f.1 ∈ Module.diffOpsOfOrder A M.module N.module n

variable {k A}

/-- Definition obligation of `HasOrder`: orders add under composition.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.1.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
private lemma HasOrder.comp {m n s : ℕ} {L M N : DiffOpCat k A} {f : L ⟶ M} {g : M ⟶ N}
    (hf : HasOrder n f) (hg : HasOrder m g) (h : m + n = s) : HasOrder s (f ≫ g) :=
  Module.comp_mem_diffOpsOfOrder s m n h hg hf

/-- Definition obligation of `HasOrder`: closed under addition.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.1.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
private lemma HasOrder.add {n : ℕ} {M N : DiffOpCat k A} {f g : M ⟶ N} (hf : HasOrder n f)
    (hg : HasOrder n g) : HasOrder n (f + g) :=
  add_mem hf hg

/-- Definition obligation of `HasOrder`: closed under negation.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.1.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
private lemma HasOrder.neg {n : ℕ} {M N : DiffOpCat k A} {f : M ⟶ N} (hf : HasOrder n f) :
    HasOrder n (-f) :=
  neg_mem hf

/-- Definition obligation of `HasOrder`: the zero operator has every order.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.1.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
lemma HasOrder.zero (n : ℕ) (M N : DiffOpCat k A) : HasOrder n (0 : M ⟶ N) :=
  zero_mem _

/-- Definition obligation of `HasOrder`: order `≤ m` implies order `≤ n` for `m ≤ n`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.1.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
private lemma HasOrder.mono {m n : ℕ} (h : m ≤ n) {M N : DiffOpCat k A} {f : M ⟶ N}
    (hf : HasOrder m f) : HasOrder n f :=
  monotone_nat_of_le_succ Module.diffOpsOfOrder_le_succ h hf

/-- Definition obligation of `HasOrder`: `A`-linear maps have order `0`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.1.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
private lemma hasOrder_ofModuleCat_map {M N : ModuleCat.{u} A} (f : M ⟶ N) :
    HasOrder 0 ((ofModuleCat k A).map f) :=
  Module.mem_diffOpsOfOrder_zero.2 fun a => by
    ext m
    simp only [Module.adSMul, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.sub_apply,
      AddMonoidHom.coe_comp, Function.comp_apply, DistribSMul.toAddMonoidHom_apply,
      AddMonoidHom.zero_apply]
    exact sub_eq_zero.2 (f.hom.map_smul a m)

/-- Definition obligation of `HasOrder`: identities have order `0`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.1.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
private lemma hasOrder_id (M : DiffOpCat k A) : HasOrder 0 (𝟙 M) :=
  hasOrder_ofModuleCat_map (𝟙 M.module)

variable (k A)

/-- The product `M × N` of the underlying `A`-modules, as an object of `DiffOpCat`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.2.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
abbrev prod (M N : DiffOpCat k A) : DiffOpCat k A := of (ModuleCat.of A (M.module × N.module))

variable {k A}

/-- The first projection `M × N → M`, of order `0`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.2.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
def prodFst (M N : DiffOpCat k A) : prod k A M N ⟶ M :=
  (ofModuleCat k A).map (ModuleCat.ofHom (LinearMap.fst A M.module N.module))

/-- The second projection `M × N → N`, of order `0`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.2.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
def prodSnd (M N : DiffOpCat k A) : prod k A M N ⟶ N :=
  (ofModuleCat k A).map (ModuleCat.ofHom (LinearMap.snd A M.module N.module))

/-- The first injection `M → M × N`, of order `0`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.2.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
def prodInl (M N : DiffOpCat k A) : M ⟶ prod k A M N :=
  (ofModuleCat k A).map (ModuleCat.ofHom (LinearMap.inl A M.module N.module))

/-- The second injection `N → M × N`, of order `0`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.2.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
def prodInr (M N : DiffOpCat k A) : N ⟶ prod k A M N :=
  (ofModuleCat k A).map (ModuleCat.ofHom (LinearMap.inr A M.module N.module))

/-- Definition obligation of `prodInl`: `inl ≫ fst = 𝟙`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.2.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
@[reassoc (attr := simp)]
private lemma prodInl_fst (M N : DiffOpCat k A) : prodInl M N ≫ prodFst M N = 𝟙 M :=
  hom_ext fun _ => rfl

/-- Definition obligation of `prodInl`: `inl ≫ snd = 0`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.2.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
@[reassoc (attr := simp)]
private lemma prodInl_snd (M N : DiffOpCat k A) : prodInl M N ≫ prodSnd M N = 0 :=
  hom_ext fun _ => rfl

/-- Definition obligation of `prodInr`: `inr ≫ fst = 0`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.2.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
@[reassoc (attr := simp)]
private lemma prodInr_fst (M N : DiffOpCat k A) : prodInr M N ≫ prodFst M N = 0 :=
  hom_ext fun _ => rfl

/-- Definition obligation of `prodInr`: `inr ≫ snd = 𝟙`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.2.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
@[reassoc (attr := simp)]
private lemma prodInr_snd (M N : DiffOpCat k A) : prodInr M N ≫ prodSnd M N = 𝟙 N :=
  hom_ext fun _ => rfl

/-- Definition obligation of `prodFst`: `fst ≫ inl + snd ≫ inr = 𝟙`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.2.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
private lemma prod_total (M N : DiffOpCat k A) :
    prodFst M N ≫ prodInl M N + prodSnd M N ≫ prodInr M N = 𝟙 (prod k A M N) :=
  hom_ext fun x => Prod.ext (add_zero x.1) (zero_add x.2)

variable (k A)

/-- The ring `D_A` of differential operators on `X = Spec A`: `End O_X` in `DiffOpCat`, the
product being composition of operators.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.2.
See more: Frenkel, Lectures on the Langlands program and conformal field theory, §3.5.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
abbrev DiffOps : Type u := End (DiffOpCat.of (k := k) (ModuleCat.of A A))

/-- `O_X = A` is a left `D_A`-module.
See more: Frenkel, Lectures on the Langlands program and conformal field theory, §3.5.
Catalogue: rt-con-d-module-affine-line. -/
instance : Module (DiffOps k A) A where
  smul P a := P.1 a
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero P := map_zero P.1
  smul_add P := map_add P.1
  add_smul _ _ _ := rfl
  zero_smul _ := rfl

/-- The order-`0` operators ⸢multiplication by `a`⸣: the ring homomorphism `A →+* D_A`.
See more: Frenkel, Lectures on the Langlands program and conformal field theory, §3.5.
Catalogue: rt-con-d-module-affine-line. -/
def mulOp : A →+* DiffOps k A where
  toFun a := ⟨DistribSMul.toAddMonoidHom A a, Module.mem_diffOps_of_order_zero fun _ => by
    ext m
    simp only [Module.adSMul, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.sub_apply,
      AddMonoidHom.coe_comp, Function.comp_apply, DistribSMul.toAddMonoidHom_apply, smul_eq_mul,
      AddMonoidHom.zero_apply]
    ring⟩
  map_one' := Subtype.ext (AddMonoidHom.ext fun m => one_smul A m)
  map_mul' a b := Subtype.ext (AddMonoidHom.ext fun m => mul_smul a b m)
  map_zero' := Subtype.ext (AddMonoidHom.ext fun m => zero_smul A m)
  map_add' a b := Subtype.ext (AddMonoidHom.ext fun m => add_smul a b m)

/-- `D_A` is a `k`-algebra through the scalar operators `c ∈ k → A`, central because every
differential operator is `k`-linear.
See more: Frenkel, Lectures on the Langlands program and conformal field theory, §3.5.
Catalogue: rt-con-d-module-affine-line. -/
instance : Algebra k (DiffOps k A) :=
  ((mulOp k A).comp (algebraMap k A)).toAlgebra' fun c P => Subtype.ext <| AddMonoidHom.ext
    fun m => by
      have h := congrArg (fun Q : A →+ A => Q m) ((Module.mem_diffOps.1 P.2).1 c)
      change P.1 (algebraMap k A c • m) - algebraMap k A c • P.1 m = 0 at h
      exact (sub_eq_zero.1 h).symm

variable {k A} in
/-- A `k`-linear derivation `ξ` of `A` (a vector field on `X = Spec A`) as an element of `D_A`,
an operator of order `≤ 1`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.2.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
def derivationOp (ξ : Derivation k A A) : DiffOps k A :=
  ⟨ξ.toLinearMap.toAddMonoidHom, Module.mem_diffOps.2 ⟨fun c => AddMonoidHom.ext fun m => by
    change ξ (algebraMap k A c • m) - algebraMap k A c • ξ m = 0
    rw [algebraMap_smul, algebraMap_smul, ξ.map_smul, sub_self],
    1, (Module.mem_diffOpsOfOrder_succ 0).2 fun a =>
      Module.mem_diffOpsOfOrder_zero.2 fun b => AddMonoidHom.ext fun m => by
        change ξ (a • b • m) - a • ξ (b • m) - b • (ξ (a • m) - a • ξ m) = 0
        simp only [smul_eq_mul, Derivation.leibniz]
        ring⟩⟩

/-- A frame of `X = Spec A`: pairwise commuting vector fields `ξ₁, …, ξₙ` forming an `A`-basis of
the tangent module `Θ_A = Der_k(A, A)` (e.g. the coordinate fields `∂/∂tᵢ` on `𝔸ⁿ`). The de Rham
functor `Ω` is built from a frame.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.2.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
structure Frame (n : ℕ) where
  /-- The frame `ξ₁, …, ξₙ`, an `A`-basis of `Θ_A`. -/
  basis : Module.Basis (Fin n) A (Derivation k A A)
  /-- The vector fields of the frame commute: `[ξᵢ, ξⱼ] = 0`. -/
  lie_eq_zero : ∀ i j, ⁅basis i, basis j⁆ = 0

variable {k A}

/-- Definition obligation of `deRhamFunctor`: a derivation has order `≤ 1`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.2.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
lemma derivationOp_mem_order (ξ : Derivation k A A) :
    (derivationOp ξ).1 ∈ Module.diffOpsOfOrder A A A 1 :=
  (Module.mem_diffOpsOfOrder_succ 0).2 fun a =>
    Module.mem_diffOpsOfOrder_zero.2 fun b => AddMonoidHom.ext fun m => by
      change ξ (a • b • m) - a • ξ (b • m) - b • (ξ (a • m) - a • ξ m) = 0
      simp only [smul_eq_mul, Derivation.leibniz]
      ring

/-- Definition obligation of `deRhamFunctor`: the vector fields of a frame commute in `D_A`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.2.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
private lemma Frame.commute {n : ℕ} (ξ : Frame k A n) (i j : Fin n) :
    Commute (derivationOp (ξ.basis i)) (derivationOp (ξ.basis j)) :=
  Subtype.ext <| AddMonoidHom.ext fun m => by
    have h := congrArg (fun D : Derivation k A A => D m) (ξ.lie_eq_zero i j)
    simp only [Derivation.commutator_apply, Derivation.zero_apply] at h
    exact sub_eq_zero.1 h

variable (k A)

/-- The functor `D` on terms: `F ↦ Diff(O_X, F)`, a right `D_A`-module by precomposition; on a
differential operator `d` it is `a ↦ d ∘ a`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.2.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
abbrev dFunctor : DiffOpCat k A ⥤ ModuleCat.{u} (DiffOps k A)ᵐᵒᵖ :=
  preadditiveCoyonedaObj (DiffOpCat.of (ModuleCat.of A A))

/-- BD's Ω-complexes on `X = Spec A` (§7.2.1, DG `Ω_X`-modules, in the form of BD's Remark and
§7.11.12): complexes of `A`-modules whose differentials are `k`-linear differential operators of
order `≤ 1` and whose `Ω¹`-action `da ↦ [d, a]` squares to zero, `[d, a] ∘ [d, a] = 0`
(automatic when `2` is invertible; `k` is any commutative ring, so it is imposed, as in the
library's `Algebra.OmegaComplex`). The underlying complex lives in `DiffOpCat k A`; morphisms
(`OmegaComplex.category`) are the `A`-linear chain maps.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.1.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
structure OmegaComplex where
  /-- The underlying complex of `A`-modules and differential operators. -/
  toComplex : CochainComplex (DiffOpCat k A) ℤ
  /-- The differentials have order `≤ 1`. -/
  hasOrder_d : ∀ i j, HasOrder 1 (toComplex.d i j)
  /-- `(da)² = 0`: the commutator `[d, a] x = d (a x) - a d x` squares to zero. -/
  commutator_commutator : ∀ (i : ℤ) (a : A),
    (Module.adSMul a (toComplex.d (i + 1) (i + 1 + 1)).1).comp
      (Module.adSMul a (toComplex.d i (i + 1)).1) = 0

namespace OmegaComplex

variable {k A}

/-- The chain maps `K → L` whose components are `A`-linear (of order `0`).
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.1.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
def homSubgroup (K L : OmegaComplex k A) : AddSubgroup (K.toComplex ⟶ L.toComplex) where
  carrier := {f | ∀ i, HasOrder 0 (f.f i)}
  add_mem' hf hg i := (hf i).add (hg i)
  zero_mem' _ := HasOrder.zero 0 _ _
  neg_mem' hf i := (hf i).neg

/-- The category `C(X, Ω)`: Ω-complexes and `A`-linear chain maps.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.1.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
instance category : Category (OmegaComplex k A) where
  Hom K L := ↥(homSubgroup K L)
  id K := ⟨𝟙 K.toComplex, fun _ => hasOrder_id _⟩
  comp f g := ⟨f.1 ≫ g.1, fun i => (f.2 i).comp (g.2 i) rfl⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

/-- `A`-linear chain maps are added componentwise.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.1.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
instance preadditive : Preadditive (OmegaComplex k A) where
  homGroup K L := inferInstanceAs (AddCommGroup ↥(homSubgroup K L))
  add_comp _ _ _ f _ _ := Subtype.ext (Preadditive.add_comp _ _ _ f.1 _ _)
  comp_add _ _ _ _ _ _ := Subtype.ext (Preadditive.comp_add _ _ _ _ _ _)

variable (k A) in
/-- The inclusion `C(X, Ω) ⥤ C(DiffOpCat k A)` into complexes of differential operators.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.1.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
def inclusion : OmegaComplex k A ⥤ CochainComplex (DiffOpCat k A) ℤ where
  obj K := K.toComplex
  map f := f.1
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The inclusion is additive.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.1.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
instance : (inclusion k A).Additive where
  map_add := rfl

variable (k A) in
/-- Homotopy in `C(X, Ω)`: an `A`-linear homotopy (every component of order `0`). It is then
automatically `Ω_X`-linear.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.1.
Catalogue: rt-con-d-derived-category-complexes-smooth-variety. -/
def homotopic : HomRel (OmegaComplex k A) := fun _ _ f g =>
  ∃ H : Homotopy ((inclusion k A).map f) ((inclusion k A).map g), ∀ i j, HasOrder 0 (H.hom i j)

/-- The differential of the mapping cone of a chain endomorphism `τ` of a complex `K` of
differential operators: `(x, y) ↦ (-d x, τ x + d y)` on `K^{i+1} × K^i`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.2.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
def coneD (K : CochainComplex (DiffOpCat k A) ℤ) (τ : K ⟶ K) (i : ℤ) :
    prod k A (K.X (i + 1)) (K.X i) ⟶ prod k A (K.X (i + 1 + 1)) (K.X (i + 1)) :=
  prodFst _ _ ≫ (-K.d (i + 1) (i + 1 + 1)) ≫ prodInl _ _ +
    prodFst _ _ ≫ τ.f (i + 1) ≫ prodInr _ _ + prodSnd _ _ ≫ K.d i (i + 1) ≫ prodInr _ _

/-- Definition obligation of `coneComplex`: the cone differential squares to zero.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.2.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
private lemma coneD_comp_coneD (K : CochainComplex (DiffOpCat k A) ℤ) (τ : K ⟶ K) (i : ℤ) :
    coneD K τ i ≫ coneD K τ (i + 1) = 0 := by
  simp only [coneD, Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
    prodInl_fst_assoc, prodInl_snd_assoc, prodInr_fst_assoc, prodInr_snd_assoc,
    Limits.zero_comp, Limits.comp_zero, add_zero, zero_add, Preadditive.neg_comp,
    Preadditive.comp_neg, HomologicalComplex.d_comp_d_assoc, HomologicalComplex.Hom.comm_assoc,
    neg_zero]
  abel

/-- Definition obligation of `cone`: the cone differential has order `≤ 1`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.2.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
private lemma hasOrder_coneD {K : CochainComplex (DiffOpCat k A) ℤ} {τ : K ⟶ K}
    (hd : ∀ i j, HasOrder 1 (K.d i j)) (hτ : ∀ i, HasOrder 1 (τ.f i)) (i : ℤ) :
    HasOrder 1 (coneD K τ i) :=
  (((hasOrder_ofModuleCat_map _).comp
      ((hd _ _).neg.comp (hasOrder_ofModuleCat_map _) rfl) rfl).add
    ((hasOrder_ofModuleCat_map _).comp
      ((hτ _).comp (hasOrder_ofModuleCat_map _) rfl) rfl)).add
    ((hasOrder_ofModuleCat_map _).comp ((hd _ _).comp (hasOrder_ofModuleCat_map _) rfl) rfl)

/-- The mapping cone of a chain endomorphism `τ` of a complex of differential operators:
`Cone(τ)^i = K^{i+1} × K^i` with differential `coneD`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.2.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
def coneComplex (K : CochainComplex (DiffOpCat k A) ℤ) (τ : K ⟶ K) :
    CochainComplex (DiffOpCat k A) ℤ :=
  CochainComplex.of (fun i => prod k A (K.X (i + 1)) (K.X i)) (coneD K τ) (coneD_comp_coneD K τ)

/-- The map of cones `(x, y) ↦ (φ x, φ y)` induced by a chain map `φ` intertwining `τ` and `τ'`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.2.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
def coneMap {K L : CochainComplex (DiffOpCat k A) ℤ} {τ : K ⟶ K} {τ' : L ⟶ L} (φ : K ⟶ L)
    (h : φ ≫ τ' = τ ≫ φ) : coneComplex K τ ⟶ coneComplex L τ' :=
  CochainComplex.ofHom
    (fun i => prodFst _ _ ≫ φ.f (i + 1) ≫ prodInl _ _ + prodSnd _ _ ≫ φ.f i ≫ prodInr _ _)
    (fun i => by
      have hc : ∀ j {Z : DiffOpCat k A} (g : L.X j ⟶ Z), φ.f j ≫ τ'.f j ≫ g = τ.f j ≫ φ.f j ≫ g :=
        fun j _ g => by
          rw [← Category.assoc, ← HomologicalComplex.comp_f, h, HomologicalComplex.comp_f,
            Category.assoc]
      simp only [coneComplex, CochainComplex.of_d, coneD, Preadditive.add_comp,
        Preadditive.comp_add, Category.assoc, prodInl_fst_assoc, prodInl_snd_assoc,
        prodInr_fst_assoc, prodInr_snd_assoc, Limits.zero_comp, Limits.comp_zero, add_zero,
        zero_add, Preadditive.neg_comp, Preadditive.comp_neg, HomologicalComplex.Hom.comm_assoc,
        hc, neg_zero]
      abel)

/-- Definition obligation of `cone`: the differential of the cone in degree `i` is `coneD`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.2.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
private lemma coneComplex_d (K : CochainComplex (DiffOpCat k A) ℤ) (τ : K ⟶ K) (i : ℤ) :
    (coneComplex K τ).d i (i + 1) = coneD K τ i :=
  CochainComplex.of_d (fun i => prod k A (K.X (i + 1)) (K.X i)) (coneD K τ) i

/-- Definition obligation of `cone`: the commutator `[coneD, a]` on `(x, y)` is
`(-[d, a] x, [τ, a] x + [d, a] y)`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.2.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
private lemma adSMul_coneD_apply (K : CochainComplex (DiffOpCat k A) ℤ) (τ : K ⟶ K) (i : ℤ)
    (a : A) (z : ((coneComplex K τ).X i).module) :
    Module.adSMul (M := ((coneComplex K τ).X i).module) (N := ((coneComplex K τ).X (i + 1)).module)
      a (coneD K τ i).1 z =
      (-Module.adSMul a (K.d (i + 1) (i + 1 + 1)).1 z.1,
        Module.adSMul a (τ.f (i + 1)).1 z.1 + Module.adSMul a (K.d i (i + 1)).1 z.2) := by
  refine Prod.ext ?_ ?_
  · change -(K.d (i + 1) (i + 1 + 1)).1 (a • z.1) + 0 + 0 -
      a • (-(K.d (i + 1) (i + 1 + 1)).1 z.1 + 0 + 0) =
        -((K.d (i + 1) (i + 1 + 1)).1 (a • z.1) - a • (K.d (i + 1) (i + 1 + 1)).1 z.1)
    rw [add_zero, add_zero, add_zero, add_zero, smul_neg]
    abel
  · change 0 + (τ.f (i + 1)).1 (a • z.1) + (K.d i (i + 1)).1 (a • z.2) -
      a • (0 + (τ.f (i + 1)).1 z.1 + (K.d i (i + 1)).1 z.2) =
        ((τ.f (i + 1)).1 (a • z.1) - a • (τ.f (i + 1)).1 z.1) +
          ((K.d i (i + 1)).1 (a • z.2) - a • (K.d i (i + 1)).1 z.2)
    rw [zero_add, zero_add, smul_add]
    abel

/-- Definition obligation of `coneOpEnd`: the commutator `[coneMap φ, a]` on `(x, y)` is
`([φ, a] x, [φ, a] y)`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.2.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
private lemma adSMul_coneMap_apply {K L : CochainComplex (DiffOpCat k A) ℤ} {τ : K ⟶ K}
    {τ' : L ⟶ L} (φ : K ⟶ L) (h : φ ≫ τ' = τ ≫ φ) (i : ℤ) (a : A)
    (z : ((coneComplex K τ).X i).module) :
    Module.adSMul a ((coneMap φ h).f i).1 z =
      (Module.adSMul a (φ.f (i + 1)).1 z.1, Module.adSMul a (φ.f i).1 z.2) := by
  refine Prod.ext ?_ ?_
  · change (φ.f (i + 1)).1 (a • z.1) + 0 - a • ((φ.f (i + 1)).1 z.1 + 0) =
      (φ.f (i + 1)).1 (a • z.1) - a • (φ.f (i + 1)).1 z.1
    rw [add_zero, add_zero]
  · change 0 + (φ.f i).1 (a • z.2) - a • (0 + (φ.f i).1 z.2) =
      (φ.f i).1 (a • z.2) - a • (φ.f i).1 z.2
    rw [zero_add, zero_add]

/-- Definition obligation of `coneFunctor`: maps of cones along equal chain maps agree.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.2.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
private lemma coneMap_congr {K L : CochainComplex (DiffOpCat k A) ℤ} {τ : K ⟶ K} {τ' : L ⟶ L}
    {φ φ' : K ⟶ L} (e : φ = φ') (h : φ ≫ τ' = τ ≫ φ) (h' : φ' ≫ τ' = τ ≫ φ') :
    coneMap φ h = coneMap φ' h' := by
  subst e; rfl

/-- Definition obligation of `coneFunctor`: the identity induces the identity.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.2.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
private lemma coneMap_id (K : CochainComplex (DiffOpCat k A) ℤ) (τ : K ⟶ K)
    (h : 𝟙 K ≫ τ = τ ≫ 𝟙 K) : coneMap (𝟙 K) h = 𝟙 (coneComplex K τ) :=
  HomologicalComplex.hom_ext _ _ fun i => by
    simp only [coneMap, coneComplex, HomologicalComplex.id_f, Category.id_comp]
    exact prod_total _ _

/-- Definition obligation of `coneFunctor`: maps of cones compose.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.2.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
private lemma coneMap_comp {K L N : CochainComplex (DiffOpCat k A) ℤ} {τ : K ⟶ K} {τ' : L ⟶ L}
    {τ'' : N ⟶ N} (φ : K ⟶ L) (ψ : L ⟶ N) (h : φ ≫ τ' = τ ≫ φ) (h' : ψ ≫ τ'' = τ' ≫ ψ) :
    coneMap φ h ≫ coneMap ψ h' = coneMap (φ ≫ ψ) (by
      rw [Category.assoc, h', ← Category.assoc, h, Category.assoc]) :=
  HomologicalComplex.hom_ext _ _ fun i => by
    simp only [coneMap, coneComplex, HomologicalComplex.comp_f, Preadditive.add_comp,
      Preadditive.comp_add,
      Category.assoc, prodInl_fst_assoc, prodInl_snd_assoc, prodInr_fst_assoc,
      prodInr_snd_assoc, Limits.zero_comp, Limits.comp_zero, add_zero, zero_add]

/-- Definition obligation of `coneFunctor`: the map of cones has the order of `φ`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.2.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
private lemma hasOrder_coneMap {K L : CochainComplex (DiffOpCat k A) ℤ} {τ : K ⟶ K} {τ' : L ⟶ L}
    {φ : K ⟶ L} (h : φ ≫ τ' = τ ≫ φ) {n : ℕ} (hφ : ∀ i, HasOrder n (φ.f i)) (i : ℤ) :
    HasOrder n ((coneMap φ h).f i) :=
  ((hasOrder_ofModuleCat_map _).comp ((hφ _).comp (hasOrder_ofModuleCat_map _) (Nat.zero_add n))
      (Nat.add_zero n)).add
    ((hasOrder_ofModuleCat_map _).comp ((hφ _).comp (hasOrder_ofModuleCat_map _) (Nat.zero_add n))
      (Nat.add_zero n))

/-- The mapping cone in `C(X, Ω)` of a chain endomorphism `τ` of order `≤ 1` whose commutators
`[τ, a]` commute with the `Ω¹`-action `[d, a]` (so that the cone keeps `(da)² = 0`).
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.2.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
def cone (K : OmegaComplex k A) (τ : K.toComplex ⟶ K.toComplex) (hτ : ∀ i, HasOrder 1 (τ.f i))
    (hτd : ∀ (i : ℤ) (a : A), (Module.adSMul a (τ.f (i + 1)).1).comp
        (Module.adSMul a (K.toComplex.d i (i + 1)).1) =
      (Module.adSMul a (K.toComplex.d i (i + 1)).1).comp (Module.adSMul a (τ.f i).1)) :
    OmegaComplex k A where
  toComplex := coneComplex K.toComplex τ
  hasOrder_d i j := by
    by_cases h : i + 1 = j
    · subst h
      rw [coneComplex_d]
      exact hasOrder_coneD K.hasOrder_d hτ i
    · rw [(coneComplex K.toComplex τ).shape i j h]
      exact HasOrder.zero 1 _ _
  commutator_commutator i a := by
    rw [coneComplex_d, coneComplex_d]
    refine AddMonoidHom.ext fun z => ?_
    rw [AddMonoidHom.comp_apply, AddMonoidHom.zero_apply]
    erw [adSMul_coneD_apply K.toComplex τ i a z]
    erw [adSMul_coneD_apply K.toComplex τ (i + 1) a]
    have h1 := DFunLike.congr_fun (K.commutator_commutator (i + 1) a) z.1
    have h2 := DFunLike.congr_fun (hτd (i + 1) a) z.1
    have h3 := DFunLike.congr_fun (K.commutator_commutator i a) z.2
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.zero_apply] at h1 h2 h3
    refine Prod.ext ?_ ?_
    · simp only [map_neg, neg_neg, h1]
      rfl
    · simp only [map_neg, map_add, h2, h3, add_zero, neg_add_cancel]
      rfl

/-- A natural family of chain endomorphisms of order `≤ 1` of a functor into `C(X, Ω)`, whose
commutators `[τ, a]` commute with the `Ω¹`-action `[d, a]`, such as the right action `m ↦ m ξ` of
a vector field on complexes of right `D_A`-modules.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.2.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
structure OpEnd {𝒞 : Type*} [Category 𝒞] (F : 𝒞 ⥤ OmegaComplex k A) where
  /-- The endomorphism of `F X`. -/
  app (X : 𝒞) : (F.obj X).toComplex ⟶ (F.obj X).toComplex
  /-- Naturality in `X`. -/
  naturality {X Y : 𝒞} (f : X ⟶ Y) : (F.map f).1 ≫ app Y = app X ≫ (F.map f).1
  /-- Every component has order `≤ 1`. -/
  hasOrder_app (X : 𝒞) (i : ℤ) : HasOrder 1 ((app X).f i)
  /-- The commutators `[τ, a]` commute with the `Ω¹`-action `[d, a]`. -/
  adSMul_comm (X : 𝒞) (i : ℤ) (a : A) :
    (Module.adSMul a ((app X).f (i + 1)).1).comp
        (Module.adSMul a ((F.obj X).toComplex.d i (i + 1)).1) =
      (Module.adSMul a ((F.obj X).toComplex.d i (i + 1)).1).comp (Module.adSMul a ((app X).f i).1)

/-- One Koszul step: `X ↦ Cone(τ_X)` for a natural endomorphism `τ` of order `≤ 1`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.2.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
def coneFunctor {𝒞 : Type*} [Category 𝒞] {F : 𝒞 ⥤ OmegaComplex k A} (τ : OpEnd F) :
    𝒞 ⥤ OmegaComplex k A where
  obj X := cone (F.obj X) (τ.app X) (τ.hasOrder_app X) (τ.adSMul_comm X)
  map f := ⟨coneMap (F.map f).1 (τ.naturality f), hasOrder_coneMap _ (F.map f).2⟩
  map_id X := Subtype.ext <|
    (coneMap_congr (congrArg Subtype.val (F.map_id X)) (τ.naturality (𝟙 X))
      ((Category.id_comp _).trans (Category.comp_id _).symm)).trans (coneMap_id _ _ _)
  map_comp f g := Subtype.ext <|
    (coneMap_congr (congrArg Subtype.val (F.map_comp f g)) (τ.naturality (f ≫ g)) _).trans
      (coneMap_comp _ _ (τ.naturality f) (τ.naturality g)).symm

/-- An endomorphism `σ` commuting with `τ`, and whose commutators `[σ, a]` commute with those of
`τ`, induces one of `coneFunctor τ`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.2.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
def coneOpEnd {𝒞 : Type*} [Category 𝒞] {F : 𝒞 ⥤ OmegaComplex k A} (τ σ : OpEnd F)
    (h : ∀ X, τ.app X ≫ σ.app X = σ.app X ≫ τ.app X)
    (ha : ∀ X i (a : A), (Module.adSMul a ((σ.app X).f i).1).comp
        (Module.adSMul a ((τ.app X).f i).1) =
      (Module.adSMul a ((τ.app X).f i).1).comp (Module.adSMul a ((σ.app X).f i).1)) :
    OpEnd (coneFunctor τ) where
  app X := coneMap (σ.app X) (h X).symm
  naturality f := (coneMap_comp _ _ (τ.naturality f) (h _).symm).trans
    ((coneMap_congr (σ.naturality f) _ _).trans
      (coneMap_comp _ _ (h _).symm (τ.naturality f)).symm)
  hasOrder_app X := hasOrder_coneMap _ (σ.hasOrder_app X)
  adSMul_comm X i a := by
    change (Module.adSMul a ((coneMap (σ.app X) (h X).symm).f (i + 1)).1).comp
        (Module.adSMul a ((coneComplex (F.obj X).toComplex (τ.app X)).d i (i + 1)).1) =
      (Module.adSMul a ((coneComplex (F.obj X).toComplex (τ.app X)).d i (i + 1)).1).comp
        (Module.adSMul a ((coneMap (σ.app X) (h X).symm).f i).1)
    rw [coneComplex_d]
    have h1 := DFunLike.congr_fun (σ.adSMul_comm X (i + 1) a)
    have h2 := DFunLike.congr_fun (σ.adSMul_comm X i a)
    have h3 := DFunLike.congr_fun (ha X (i + 1) a)
    simp only [AddMonoidHom.comp_apply] at h1 h2 h3
    refine AddMonoidHom.ext fun z => ?_
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply]
    erw [adSMul_coneD_apply (F.obj X).toComplex (τ.app X) i a z,
      adSMul_coneMap_apply (σ.app X) (h X).symm i a z,
      adSMul_coneMap_apply (σ.app X) (h X).symm (i + 1) a,
      adSMul_coneD_apply (F.obj X).toComplex (τ.app X) i a]
    refine Prod.ext ?_ ?_
    · simp only [map_neg, h1]
    · simp only [map_add, h2, h3]

/-- Definition obligation of `koszul`: the induced endomorphisms of the cone commute.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.2.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
private lemma coneOpEnd_comm {𝒞 : Type*} [Category 𝒞] {F : 𝒞 ⥤ OmegaComplex k A}
    {τ σ σ' : OpEnd F} (h : ∀ X, τ.app X ≫ σ.app X = σ.app X ≫ τ.app X)
    (h' : ∀ X, τ.app X ≫ σ'.app X = σ'.app X ≫ τ.app X) (ha ha') (X : 𝒞)
    (hσ : σ.app X ≫ σ'.app X = σ'.app X ≫ σ.app X) :
    (coneOpEnd τ σ h ha).app X ≫ (coneOpEnd τ σ' h' ha').app X =
      (coneOpEnd τ σ' h' ha').app X ≫ (coneOpEnd τ σ h ha).app X :=
  (coneMap_comp _ _ (h X).symm (h' X).symm).trans
    ((coneMap_congr hσ _ _).trans (coneMap_comp _ _ (h' X).symm (h X).symm).symm)

/-- Definition obligation of `koszul`: the commutators of the induced endomorphisms of the cone
commute.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.2.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
private lemma coneOpEnd_adSMul_comm {𝒞 : Type*} [Category 𝒞] {F : 𝒞 ⥤ OmegaComplex k A}
    {τ σ σ' : OpEnd F} (h : ∀ X, τ.app X ≫ σ.app X = σ.app X ≫ τ.app X)
    (h' : ∀ X, τ.app X ≫ σ'.app X = σ'.app X ≫ τ.app X) (ha ha') (X : 𝒞)
    (hσa : ∀ n (a : A), (Module.adSMul a ((σ.app X).f n).1).comp
        (Module.adSMul a ((σ'.app X).f n).1) =
      (Module.adSMul a ((σ'.app X).f n).1).comp (Module.adSMul a ((σ.app X).f n).1))
    (n : ℤ) (a : A) :
    (Module.adSMul a (((coneOpEnd τ σ h ha).app X).f n).1).comp
        (Module.adSMul a (((coneOpEnd τ σ' h' ha').app X).f n).1) =
      (Module.adSMul a (((coneOpEnd τ σ' h' ha').app X).f n).1).comp
        (Module.adSMul a (((coneOpEnd τ σ h ha).app X).f n).1) := by
  change (Module.adSMul a ((coneMap (σ.app X) (h X).symm).f n).1).comp
      (Module.adSMul a ((coneMap (σ'.app X) (h' X).symm).f n).1) =
    (Module.adSMul a ((coneMap (σ'.app X) (h' X).symm).f n).1).comp
      (Module.adSMul a ((coneMap (σ.app X) (h X).symm).f n).1)
  have h1 := DFunLike.congr_fun (hσa (n + 1) a)
  have h2 := DFunLike.congr_fun (hσa n a)
  simp only [AddMonoidHom.comp_apply] at h1 h2
  refine AddMonoidHom.ext fun z => ?_
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply]
  erw [adSMul_coneMap_apply (σ'.app X) (h' X).symm n a z,
    adSMul_coneMap_apply (σ.app X) (h X).symm n a z,
    adSMul_coneMap_apply (σ.app X) (h X).symm n a,
    adSMul_coneMap_apply (σ'.app X) (h' X).symm n a]
  refine Prod.ext ?_ ?_
  · exact h1 z.1
  · exact h2 z.2

/-- Definition obligation of `koszul`: one Koszul step, the cone of `τ i` with the induced family.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.2.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
private def koszulStep {𝒞 : Type*} [Category 𝒞] {ι : Type*}
    (K : Σ G : 𝒞 ⥤ OmegaComplex k A,
      {τ : ι → OpEnd G // (∀ i j X, (τ i).app X ≫ (τ j).app X = (τ j).app X ≫ (τ i).app X) ∧
        ∀ i j X n (a : A), (Module.adSMul a (((τ i).app X).f n).1).comp
            (Module.adSMul a (((τ j).app X).f n).1) =
          (Module.adSMul a (((τ j).app X).f n).1).comp (Module.adSMul a (((τ i).app X).f n).1)})
    (i : ι) : Σ G : 𝒞 ⥤ OmegaComplex k A,
      {τ : ι → OpEnd G // (∀ i j X, (τ i).app X ≫ (τ j).app X = (τ j).app X ≫ (τ i).app X) ∧
        ∀ i j X n (a : A), (Module.adSMul a (((τ i).app X).f n).1).comp
            (Module.adSMul a (((τ j).app X).f n).1) =
          (Module.adSMul a (((τ j).app X).f n).1).comp (Module.adSMul a (((τ i).app X).f n).1)} :=
  ⟨coneFunctor (K.2.1 i),
    fun j => coneOpEnd (K.2.1 i) (K.2.1 j) (fun X => K.2.2.1 i j X)
      (fun X n a => K.2.2.2 j i X n a),
    fun j j' X => coneOpEnd_comm (fun X => K.2.2.1 i j X) (fun X => K.2.2.1 i j' X)
      (fun X n a => K.2.2.2 j i X n a) (fun X n a => K.2.2.2 j' i X n a) X (K.2.2.1 j j' X),
    fun j j' X n a => coneOpEnd_adSMul_comm (fun X => K.2.2.1 i j X)
      (fun X => K.2.2.1 i j' X) (fun X n a => K.2.2.2 j i X n a)
      (fun X n a => K.2.2.2 j' i X n a) X (fun n a => K.2.2.2 j j' X n a) n a⟩

/-- The Koszul complexes of a commuting family `σ` of natural endomorphisms (whose commutators
`[σᵢ, a]` also commute) along a list of indices: the iterated cone, with the induced family.
See more: Beilinson–Drinfeld, Quantization of Hitchin's Integrable System and Hecke Eigensheaves,
§7.2.2.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
def koszul {𝒞 : Type*} [Category 𝒞] {ι : Type*} (F : 𝒞 ⥤ OmegaComplex k A) (σ : ι → OpEnd F)
    (hσ : ∀ i j X, (σ i).app X ≫ (σ j).app X = (σ j).app X ≫ (σ i).app X)
    (hσa : ∀ i j X n (a : A), (Module.adSMul a (((σ i).app X).f n).1).comp
        (Module.adSMul a (((σ j).app X).f n).1) =
      (Module.adSMul a (((σ j).app X).f n).1).comp (Module.adSMul a (((σ i).app X).f n).1)) :
    List ι → Σ G : 𝒞 ⥤ OmegaComplex k A,
      {τ : ι → OpEnd G // (∀ i j X, (τ i).app X ≫ (τ j).app X = (τ j).app X ≫ (τ i).app X) ∧
        ∀ i j X n (a : A), (Module.adSMul a (((τ i).app X).f n).1).comp
            (Module.adSMul a (((τ j).app X).f n).1) =
          (Module.adSMul a (((τ j).app X).f n).1).comp (Module.adSMul a (((τ i).app X).f n).1)}
  | [] => ⟨F, σ, hσ, hσa⟩
  | i :: l => koszulStep (koszul F σ hσ hσa l) i

/-- Definition obligation of `koszul`: one more index is one more cone, on the step before.
See more: Beilinson–Drinfeld, Quantization of Hitchin's Integrable System and Hecke Eigensheaves,
§7.2.2.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
private lemma koszul_cons_fst {𝒞 : Type*} [Category 𝒞] {ι : Type*} (F : 𝒞 ⥤ OmegaComplex k A)
    (σ : ι → OpEnd F) (hσ hσa) (i : ι) (l : List ι) :
    (koszul F σ hσ hσa (i :: l)).1 = coneFunctor ((koszul F σ hσ hσa l).2.1 i) :=
  rfl

/-- Definition obligation of `koszul`: the empty list gives the functor and family themselves.
See more: Beilinson–Drinfeld, Quantization of Hitchin's Integrable System and Hecke Eigensheaves,
§7.2.2.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
private lemma koszul_nil_snd {𝒞 : Type*} [Category 𝒞] {ι : Type*} (F : 𝒞 ⥤ OmegaComplex k A)
    (σ : ι → OpEnd F) (hσ hσa) : (koszul F σ hσ hσa []).2.1 = σ :=
  rfl

end OmegaComplex

/-- The homotopy category `K(X, Ω)`: `C(X, Ω)` modulo `A`-linear homotopies.
See more: Beilinson–Drinfeld, Quantization of Hitchin's Integrable System and Hecke Eigensheaves,
§7.2.1.
Catalogue: rt-con-d-derived-category-complexes-smooth-variety. -/
abbrev OmegaHomotopyCategory : Type _ := CategoryTheory.Quotient (OmegaComplex.homotopic k A)

/-- The DG functor `D : C(X, Ω) → C(X, D)`, `F ↦ Diff(O, F)` termwise, defined through the
inclusion of Ω-complexes into complexes of differential operators.
See more: Beilinson–Drinfeld, Quantization of Hitchin's Integrable System and Hecke Eigensheaves,
§7.2.2.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
abbrev dComplexFunctor : OmegaComplex k A ⥤ CochainComplex (ModuleCat.{u} (DiffOps k A)ᵐᵒᵖ) ℤ :=
  OmegaComplex.inclusion k A ⋙ (dFunctor k A).mapHomologicalComplex _

/-- `D` on homotopy categories, `K(X, Ω) ⥤ K(X, D)`: `A`-linear homotopies go to homotopies.
See more: Beilinson–Drinfeld, Quantization of Hitchin's Integrable System and Hecke Eigensheaves,
§7.2.7, formula (308).
Catalogue: rt-con-d-derived-category-complexes-smooth-variety. -/
def dHomotopyFunctor :
    OmegaHomotopyCategory k A ⥤ HomotopyCategory (ModuleCat.{u} (DiffOps k A)ᵐᵒᵖ) (.up ℤ) :=
  CategoryTheory.Quotient.lift _ (dComplexFunctor k A ⋙ HomotopyCategory.quotient _ _)
    fun _ _ _ _ ⟨H, _⟩ => HomotopyCategory.eq_of_homotopy _ _ ((dFunctor k A).mapHomotopy H)

/-- D-quasi-isomorphisms of Ω-complexes: morphisms of `K(X, Ω)` whose image under `D` is a
quasi-isomorphism, i.e. which induce isomorphisms on `H_D = H ∘ D`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's Integrable System and Hecke Eigensheaves,
§7.2.7, formula (308).
Catalogue: rt-con-d-derived-category-complexes-smooth-variety. -/
def dQuasiIso : MorphismProperty (OmegaHomotopyCategory k A) :=
  (HomotopyCategory.quasiIso _ _).inverseImage (dHomotopyFunctor k A)

/-- The D-derived category `D(X, Ω)`: `K(X, Ω)` localized at the D-quasi-isomorphisms.
See more: Beilinson–Drinfeld, Quantization of Hitchin's Integrable System and Hecke Eigensheaves,
§7.2.7, formula (308).
See more: Beilinson–Drinfeld, Quantization of Hitchin's Integrable System and Hecke Eigensheaves,
§7.11.14–7.11.15.
Catalogue: rt-con-d-derived-category-complexes-smooth-variety. -/
abbrev DDerivedCategory : Type _ := (dQuasiIso k A).Localization

/-- The derived category `D(X, D) = DM_r(X)` of right `D_A`-modules.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.7, formula (308).
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.11.14–7.11.15.
Catalogue: rt-con-d-derived-category-complexes-smooth-variety. -/
abbrev RightDModDerivedCategory [HasDerivedCategory (ModuleCat.{u} (DiffOps k A)ᵐᵒᵖ)] :
    Type _ := DerivedCategory (ModuleCat.{u} (DiffOps k A)ᵐᵒᵖ)

/-- `A ⊆ D_A` acting on right `D_A`-modules: `a ↦ op (mulOp a)` (`A` is commutative).
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.2.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
def rightAlgebraMap : A →+* (DiffOps k A)ᵐᵒᵖ :=
  (mulOp k A).toOpposite fun a b => (Commute.all a b).map _

/-- The `O_X`-module underlying a right `D_A`-module, `D_A`-linear maps becoming operators of
order `0`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.2.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
noncomputable def forgetRight : ModuleCat.{u} (DiffOps k A)ᵐᵒᵖ ⥤ DiffOpCat k A :=
  ModuleCat.restrictScalars (rightAlgebraMap k A) ⋙ ofModuleCat k A

/-- `forgetRight` is additive.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.2.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
instance : (forgetRight k A).Additive := by
  unfold forgetRight; infer_instance

/-- A complex of right `D_A`-modules as an Ω-complex (its differentials are `A`-linear): the
forgetful functor `C(X, D) ⥤ C(X, Ω)`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.2.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
noncomputable def forgetRightComplex :
    CochainComplex (ModuleCat.{u} (DiffOps k A)ᵐᵒᵖ) ℤ ⥤ OmegaComplex k A where
  obj M := ⟨((forgetRight k A).mapHomologicalComplex _).obj M,
    fun _ _ => (hasOrder_ofModuleCat_map _).mono (Nat.zero_le 1),
    fun i a => (congrArg (fun g => AddMonoidHom.comp _ g) (Module.mem_diffOpsOfOrder_zero.1
      (hasOrder_ofModuleCat_map ((ModuleCat.restrictScalars (rightAlgebraMap k A)).map
        (M.d i (i + 1)))) a)).trans (AddMonoidHom.comp_zero _)⟩
  map f := ⟨((forgetRight k A).mapHomologicalComplex _).map f,
    fun _ => hasOrder_ofModuleCat_map _⟩
  map_id M := Subtype.ext (((forgetRight k A).mapHomologicalComplex _).map_id M)
  map_comp f g := Subtype.ext (((forgetRight k A).mapHomologicalComplex _).map_comp f g)

variable {k A} in
/-- Auxiliary lemma for `rightMul`: `[· P, a] = · [a, P]` on a right `D_A`-module.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.2.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
private lemma adSMul_rightMul (M : ModuleCat.{u} (DiffOps k A)ᵐᵒᵖ) (P : DiffOps k A) (a : A) :
    Module.adSMul (M := ((forgetRight k A).obj M).module) (N := ((forgetRight k A).obj M).module)
      a (DistribSMul.toAddMonoidHom M (MulOpposite.op P)) =
      DistribSMul.toAddMonoidHom M (MulOpposite.op (mulOp k A a * P - P * mulOp k A a)) := by
  refine AddMonoidHom.ext fun (m : M) => ?_
  change MulOpposite.op P • MulOpposite.op (mulOp k A a) • m -
      MulOpposite.op (mulOp k A a) • MulOpposite.op P • m = _
  rw [← mul_smul, ← mul_smul, ← sub_smul, ← MulOpposite.op_mul, ← MulOpposite.op_mul,
    ← MulOpposite.op_sub]
  rfl

variable {k A} in
/-- Auxiliary lemma for `rightMul`: `[a, P]` is `-[P, a]`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.2.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
private lemma mulOp_mul_sub_val (P : DiffOps k A) (a : A) :
    (mulOp k A a * P - P * mulOp k A a).1 = -Module.adSMul a P.1 := by
  ext m
  change a • P.1 m - P.1 (a • m) = -(P.1 (a • m) - a • P.1 m)
  abel

variable {k A} in
/-- Auxiliary lemma for `rightMul`: `· P` has the order of `P`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.2.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
private lemma rightMul_mem_order (M : ModuleCat.{u} (DiffOps k A)ᵐᵒᵖ) :
    ∀ (n : ℕ) (P : DiffOps k A), P.1 ∈ Module.diffOpsOfOrder A A A n →
      DistribSMul.toAddMonoidHom M (MulOpposite.op P) ∈
        Module.diffOpsOfOrder A ((forgetRight k A).obj M).module
          ((forgetRight k A).obj M).module n
  | 0, P, hP => Module.mem_diffOpsOfOrder_zero.2 fun a => by
      have h : mulOp k A a * P - P * mulOp k A a = 0 := Subtype.ext <| by
        rw [mulOp_mul_sub_val, Module.mem_diffOpsOfOrder_zero.1 hP a, neg_zero]; rfl
      rw [adSMul_rightMul, h]
      ext m
      exact zero_smul _ m
  | n + 1, P, hP => (Module.mem_diffOpsOfOrder_succ n).2 fun a => by
      rw [adSMul_rightMul]
      exact rightMul_mem_order M n _ (by
        rw [mulOp_mul_sub_val]
        exact neg_mem ((Module.mem_diffOpsOfOrder_succ n).1 hP a))

variable {k A} in
/-- Definition obligation of `rightMul`: `· P` is a differential operator.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.2.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
private lemma rightMul_mem (M : ModuleCat.{u} (DiffOps k A)ᵐᵒᵖ) (P : DiffOps k A) :
    DistribSMul.toAddMonoidHom M (MulOpposite.op P) ∈
      Module.diffOps k A ((forgetRight k A).obj M).module ((forgetRight k A).obj M).module := by
  obtain ⟨-, n, hn⟩ := Module.mem_diffOps.1 P.2
  refine Module.mem_diffOps.2 ⟨fun c => ?_, n, rightMul_mem_order M n P hn⟩
  have hc : mulOp k A (algebraMap k A c) * P - P * mulOp k A (algebraMap k A c) = 0 :=
    sub_eq_zero.2 (Algebra.commutes c P)
  rw [adSMul_rightMul, hc]
  ext m
  exact zero_smul _ m

/-- The right action `m ↦ m · P` of `P ∈ D_A` on a right `D_A`-module, a differential operator
on the underlying `O_X`-module, natural in the module.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.2.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
def rightMul (P : DiffOps k A) : forgetRight k A ⟶ forgetRight k A where
  app M := ⟨DistribSMul.toAddMonoidHom M (MulOpposite.op P), rightMul_mem M P⟩
  naturality _ _ f := hom_ext fun m => (f.hom.map_smul (MulOpposite.op P) m).symm

variable {k A} in
/-- Definition obligation of `deRhamFunctor`: `(m · P) · Q = m · (P Q)`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.2.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
private lemma rightMul_comp (P Q : DiffOps k A) :
    rightMul k A P ≫ rightMul k A Q = rightMul k A (P * Q) :=
  NatTrans.ext <| funext fun M => hom_ext fun (m : M) => by
    change MulOpposite.op Q • MulOpposite.op P • m = MulOpposite.op (P * Q) • m
    rw [MulOpposite.op_mul, mul_smul]

/-- The right action `m ↦ m · P` of an operator `P` of order `≤ 1` on complexes of right
`D_A`-modules, as a natural endomorphism of `forgetRightComplex`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.2.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
noncomputable def rightMulOpEnd (P : DiffOps k A) (hP : P.1 ∈ Module.diffOpsOfOrder A A A 1) :
    OmegaComplex.OpEnd (forgetRightComplex k A) where
  app M := (NatTrans.mapHomologicalComplex (rightMul k A P) (.up ℤ)).app M
  naturality f := (NatTrans.mapHomologicalComplex (rightMul k A P) (.up ℤ)).naturality f
  hasOrder_app M i := rightMul_mem_order (M.X i) 1 P hP
  adSMul_comm M i a := by
    have h0 : Module.adSMul a (((forgetRightComplex k A).obj M).toComplex.d i (i + 1)).1 = 0 :=
      Module.mem_diffOpsOfOrder_zero.1 (hasOrder_ofModuleCat_map
        ((ModuleCat.restrictScalars (rightAlgebraMap k A)).map (M.d i (i + 1)))) a
    rw [h0, AddMonoidHom.comp_zero, AddMonoidHom.zero_comp]

variable {k A} in
/-- Definition obligation of `deRhamFunctor`: `[· P, a] = · (a P - P a)` on complexes.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.2.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
private lemma adSMul_rightMulOpEnd (P : DiffOps k A) (hP : P.1 ∈ Module.diffOpsOfOrder A A A 1)
    (M : CochainComplex (ModuleCat.{u} (DiffOps k A)ᵐᵒᵖ) ℤ) (n : ℤ) (a : A) :
    Module.adSMul a (((rightMulOpEnd k A P hP).app M).f n).1 =
      DistribSMul.toAddMonoidHom (M.X n) (MulOpposite.op (mulOp k A a * P - P * mulOp k A a)) :=
  adSMul_rightMul (M.X n) P a

variable {k A} in
/-- Definition obligation of `deRhamFunctor`: `[a, ξ] = -ξ(a)` in `D_A` for a vector field `ξ`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.2.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
private lemma mulOp_mul_sub_derivationOp (ξ : Derivation k A A) (a : A) :
    mulOp k A a * derivationOp ξ - derivationOp ξ * mulOp k A a = mulOp k A (-ξ a) :=
  Subtype.ext <| AddMonoidHom.ext fun m => by
    change a • ξ m - ξ (a • m) = (-ξ a) • m
    rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring

variable {k A} in
/-- Definition obligation of `deRhamFunctor`: the commutators `[· ξ, a] = · (-ξ(a))` of the right
actions of two vector fields commute.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.2.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
private lemma rightMulOpEnd_adSMul_comm (ξ ζ : Derivation k A A)
    (M : CochainComplex (ModuleCat.{u} (DiffOps k A)ᵐᵒᵖ) ℤ) (n : ℤ) (a : A) :
    (Module.adSMul a
        (((rightMulOpEnd k A (derivationOp ξ) (derivationOp_mem_order ξ)).app M).f n).1).comp
      (Module.adSMul a
        (((rightMulOpEnd k A (derivationOp ζ) (derivationOp_mem_order ζ)).app M).f n).1) =
    (Module.adSMul a
        (((rightMulOpEnd k A (derivationOp ζ) (derivationOp_mem_order ζ)).app M).f n).1).comp
      (Module.adSMul a
        (((rightMulOpEnd k A (derivationOp ξ) (derivationOp_mem_order ξ)).app M).f n).1) := by
  rw [adSMul_rightMulOpEnd, adSMul_rightMulOpEnd, mulOp_mul_sub_derivationOp,
    mulOp_mul_sub_derivationOp]
  refine AddMonoidHom.ext fun x => ?_
  change MulOpposite.op (mulOp k A (-ξ a)) • MulOpposite.op (mulOp k A (-ζ a)) •
      (show M.X n from x) =
    MulOpposite.op (mulOp k A (-ζ a)) • MulOpposite.op (mulOp k A (-ξ a)) • (show M.X n from x)
  rw [smul_smul, smul_smul, ← MulOpposite.op_mul, ← MulOpposite.op_mul, ← map_mul, ← map_mul,
    mul_comm]

variable {k A} in
/-- The de Rham functor `Ω : C(X, D) → C(X, Ω)` on `X = Spec A` with a frame `ξ₁, …, ξₙ` of
commuting vector fields (`Θ_A = ⊕ A ξᵢ`): `Ω(M)` is the de Rham complex
`M ⊗_{O} Λ^{-•} Θ_X = M ⊗_{D_X} DR_X` of the complex of right `D_A`-modules `M`, realised as the
Koszul complex of the right actions `m ↦ m ξᵢ` (the iterated mapping cone, the total complex with
`Ω(M)^i = ⊕_{a - b = i} M^a ⊗ Λ^b kⁿ`). Its differentials are differential operators of order
`≤ 1`, so it is an Ω-complex. For `n = 1`, `Ω(M) = Cone(· ξ : M → M)`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.2.2.
Catalogue: rt-con-de-rham-complex-drx-adjoint-functors-d-between-complexes-d-c. -/
noncomputable def deRhamFunctor {n : ℕ} (ξ : Frame k A n) :
    CochainComplex (ModuleCat.{u} (DiffOps k A)ᵐᵒᵖ) ℤ ⥤ OmegaComplex k A :=
  (OmegaComplex.koszul (forgetRightComplex k A)
    (fun i => rightMulOpEnd k A (derivationOp (ξ.basis i)) (derivationOp_mem_order _))
    (fun i j M => HomologicalComplex.hom_ext _ _ fun m => by
      change (rightMul k A _ ≫ rightMul k A _).app (M.X m) =
        (rightMul k A _ ≫ rightMul k A _).app (M.X m)
      rw [rightMul_comp, rightMul_comp, (ξ.commute i j).eq])
    (fun i j M m a => rightMulOpEnd_adSMul_comm _ _ M m a)
    (List.finRange n)).1

end DiffOpCat

namespace Polynomial

variable (k : Type u) [CommRing k]

/-- `∂_t` as an element of `D_{k[t]}` (an operator of order `1`).
See more: Frenkel, Lectures on the Langlands program and conformal field theory, §3.5.
Catalogue: rt-con-d-module-affine-line. -/
noncomputable def derivativeOp : DiffOpCat.DiffOps k k[X] :=
  ⟨derivative.toAddMonoidHom, Module.mem_diffOps.2 ⟨fun c => AddMonoidHom.ext fun m => by
    show derivative (algebraMap k k[X] c * m) - algebraMap k k[X] c * derivative m = 0
    rw [Polynomial.algebraMap_eq, derivative_mul, derivative_C]; ring,
    1, (Module.mem_diffOpsOfOrder_succ 0).2 fun a =>
      Module.mem_diffOpsOfOrder_zero.2 fun b => AddMonoidHom.ext fun m => by
        show derivative (a * (b * m)) - a * derivative (b * m) -
          b * (derivative (a * m) - a * derivative m) = 0
        simp only [derivative_mul]; ring⟩⟩

/-- The Euler operator `t∂_t − λ` in `D_{k[t]}`.
See more: Frenkel, Lectures on the Langlands program and conformal field theory, §3.5.
Catalogue: rt-con-d-module-affine-line. -/
noncomputable def eulerOp (lam : k) : DiffOpCat.DiffOps k k[X] :=
  DiffOpCat.mulOp k k[X] X * derivativeOp k - DiffOpCat.mulOp k k[X] (C lam)

/-- The D-module `Δ_λ = D/D·(t∂_t − λ)` on the affine line, a left `D_{k[t]}`-module.
See more: Frenkel, Lectures on the Langlands program and conformal field theory, §3.5.
Catalogue: rt-con-d-module-affine-line. -/
abbrev EulerDModule (lam : k) : Type u :=
  DiffOpCat.DiffOps k k[X] ⧸ Submodule.span (DiffOpCat.DiffOps k k[X]) {eulerOp k lam}

end Polynomial

namespace CategoryTheory

variable {C : ℕ → Type u} [∀ i, Category.{v} (C i)] (r : ∀ i, C (i + 1) ⥤ C i)
  (W : ∀ i, MorphismProperty (C i))

/-- An Ω-complex on `Y· = (Y₁ ⊂ Y₂ ⊂ …)`: objects `Fᵢ` of the categories `C i` (Ω-complexes on
`Yᵢ`) with structure maps `aᵢ : Fᵢ₊₁|Yᵢ → Fᵢ` (restriction `r i`) that are in `W i`
(D-quasi-isomorphisms).
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.3.12.
Catalogue: rt-def-complex-non-quasi-compact-smooth-stack-compatible-system. -/
structure CompatibleSystem where
  /-- The term `Fᵢ` on `Yᵢ`. -/
  obj : ∀ i, C i
  /-- The structure map `aᵢ : Fᵢ₊₁|Yᵢ → Fᵢ`. -/
  str : ∀ i, (r i).obj (obj (i + 1)) ⟶ obj i
  /-- Each `aᵢ` is a D-quasi-isomorphism. -/
  str_mem : ∀ i, W i (str i)

namespace CompatibleSystem

variable {r W}

/-- Morphisms of systems: families commuting with the structure maps.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.3.12.
Catalogue: rt-def-complex-non-quasi-compact-smooth-stack-compatible-system. -/
@[ext]
structure Hom (F G : CompatibleSystem r W) where
  /-- The component on `Yᵢ`. -/
  app : ∀ i, F.obj i ⟶ G.obj i
  /-- Compatibility with the structure maps. -/
  comm : ∀ i, (r i).map (app (i + 1)) ≫ G.str i = F.str i ≫ app i

/-- The category `C(Y·, Ω)`, composition componentwise.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.3.12.
Catalogue: rt-def-complex-non-quasi-compact-smooth-stack-compatible-system. -/
instance category : Category (CompatibleSystem r W) where
  Hom := Hom
  id F := ⟨fun _ => 𝟙 _, fun _ => by
    simp only [Functor.map_id, Category.id_comp, Category.comp_id]⟩
  comp f g := ⟨fun i => f.app i ≫ g.app i, fun i => by
    rw [Functor.map_comp, Category.assoc, g.comm, ← Category.assoc, f.comm, Category.assoc]⟩
  id_comp _ := Hom.ext (funext fun _ => Category.id_comp _)
  comp_id _ := Hom.ext (funext fun _ => Category.comp_id _)
  assoc _ _ _ := Hom.ext (funext fun _ => Category.assoc _ _ _)

variable (r W) in
/-- D-quasi-isomorphisms of systems: every component is one (`H_D(F)|Yᵢ = H_D(Fᵢ)`).
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.3.12.
Catalogue: rt-def-complex-non-quasi-compact-smooth-stack-compatible-system. -/
def weq : MorphismProperty (CompatibleSystem r W) := fun _ _ f => ∀ i, W i (Hom.app f i)

variable (r W) in
/-- The category `D(Y·, Ω)`: systems localized at the D-quasi-isomorphisms.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.3.12.
Catalogue: rt-def-complex-non-quasi-compact-smooth-stack-compatible-system. -/
abbrev DerivedCat : Type _ := (weq r W).Localization

end CompatibleSystem

end CategoryTheory
