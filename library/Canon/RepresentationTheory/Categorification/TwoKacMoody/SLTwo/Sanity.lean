import Canon.RepresentationTheory.Categorification.TwoKacMoody.SLTwo
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Subobject
import Mathlib.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.Algebra.Lie.SerreConstruction
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.Preadditive.Schur

noncomputable section

open CategoryTheory Limits CategoryTheory.Abelian

namespace TwoKacMoody.SlTwo.Sanity

open TwoKacMoody.SlTwo

attribute [local instance] LieRing.ofAssociativeRing

theorem hasCoproduct_of_isZero_of_notMem {C : Type*} [Category C] [HasZeroMorphisms C]
    [HasFiniteCoproducts C] {α : Type*} (f : α → C) (s : Finset α)
    (h : ∀ a, a ∉ s → IsZero (f a)) : HasCoproduct f := by
  classical
  let c : Cofan f := Cofan.mk (∐ fun a : s => f a)
    fun a => if ha : a ∈ s then Sigma.ι (fun a : s => f a) ⟨a, ha⟩ else 0
  refine HasColimit.mk ⟨c, Cofan.IsColimit.mk c
    (fun t => Sigma.desc (f := fun a : s => f a) fun a => t.inj a) ?_ ?_⟩
  · intro t a
    by_cases ha : a ∈ s
    · simp [c, ha]
    · exact (h a ha).eq_of_src _ _
  · intro t m hm
    refine Sigma.hom_ext (f := fun a : s => f a) _ _ fun b => ?_
    obtain ⟨a, ha⟩ := b
    simpa [c, ha] using hm a

theorem addEnd_mul_apply {K : Type*} [AddCommGroup K] (x y : AddMonoid.End K) (v : K) :
    (x * y) v = x (y v) := rfl

theorem addEnd_sub_apply {K : Type*} [AddCommGroup K] (x y : AddMonoid.End K) (v : K) :
    (x - y) v = x v - y v := rfl

theorem addEnd_neg_apply {K : Type*} [AddCommGroup K] (x : AddMonoid.End K) (v : K) :
    (-x) v = -x v := rfl

theorem addEnd_nsmul_apply {K : Type*} [AddCommGroup K] (n : ℕ) (x : AddMonoid.End K) (v : K) :
    (n • x) v = n • x v := rfl

theorem h_e_apply {K : Type*} [AddCommGroup K] {e f : AddMonoid.End K}
    (hhe : (e * f - f * e) * e - e * (e * f - f * e) = 2 • e) (x : K) :
    (e * f - f * e) (e x) = e ((e * f - f * e) x) + 2 • e x := by
  have := congrArg (· x) hhe
  simp only [addEnd_sub_apply, addEnd_mul_apply, addEnd_nsmul_apply] at this ⊢
  rw [← this]; abel

theorem h_f_apply {K : Type*} [AddCommGroup K] {e f : AddMonoid.End K}
    (hhf : (e * f - f * e) * f - f * (e * f - f * e) = -(2 • f)) (x : K) :
    (e * f - f * e) (f x) = f ((e * f - f * e) x) - 2 • f x := by
  have := congrArg (· x) hhf
  simp only [addEnd_sub_apply, addEnd_mul_apply, addEnd_neg_apply, addEnd_nsmul_apply] at this ⊢
  rw [sub_eq_iff_eq_add] at this
  rw [this]; abel

theorem h_pow_f_pow_e {K : Type*} [AddCommGroup K] {e f : AddMonoid.End K}
    (hhe : (e * f - f * e) * e - e * (e * f - f * e) = 2 • e)
    (hhf : (e * f - f * e) * f - f * (e * f - f * e) = -(2 • f)) (w : K) (m : ℤ)
    (hw : (e * f - f * e) w = m • w) (a b : ℕ) :
    (e * f - f * e) ((f ^ a) ((e ^ b) w)) = (m + 2 * b - 2 * a) • (f ^ a) ((e ^ b) w) := by
  induction a with
  | zero =>
    simp only [pow_zero, AddMonoid.End.coe_one, id_eq, Nat.cast_zero, mul_zero, sub_zero]
    induction b with
    | zero => simpa using hw
    | succ b ih =>
      rw [pow_succ', addEnd_mul_apply, h_e_apply hhe, ih, map_zsmul]
      push_cast; module
  | succ a ih =>
    rw [pow_succ', addEnd_mul_apply, h_f_apply hhf, ih, map_zsmul]
    push_cast; module

theorem e_f_pow_succ {K : Type*} [AddCommGroup K] {e f : AddMonoid.End K}
    (hhf : (e * f - f * e) * f - f * (e * f - f * e) = -(2 • f)) (x : K) (μ : ℤ)
    (hx : (e * f - f * e) x = μ • x) (a : ℕ) :
    ∃ c : ℤ, e ((f ^ (a + 1)) x) = (f ^ (a + 1)) (e x) + c • (f ^ a) x := by
  have hef : ∀ y, e (f y) = f (e y) + (e * f - f * e) y := fun y => by
    simp only [addEnd_sub_apply, addEnd_mul_apply]; abel
  have hh : ∀ n : ℕ, (e * f - f * e) ((f ^ n) x) = (μ - 2 * n) • (f ^ n) x := fun n => by
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [pow_succ', addEnd_mul_apply, h_f_apply hhf, ih, map_zsmul]
      push_cast; module
  induction a with
  | zero => exact ⟨μ, by simpa [hx] using hef x⟩
  | succ a ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c + (μ - 2 * (a + 1 : ℕ)), ?_⟩
    have hp : ∀ (n : ℕ) y, f ((f ^ n) y) = (f ^ (n + 1)) y := fun n y => by
      rw [pow_succ', addEnd_mul_apply]
    rw [← hp (a + 1), hef, hc, map_add, map_zsmul, hh, hp, hp, add_smul]
    abel

theorem exists_finset_stable_of_weight {K : Type*} [AddCommGroup K] {e f : AddMonoid.End K}
    (hhe : (e * f - f * e) * e - e * (e * f - f * e) = 2 • e)
    (hhf : (e * f - f * e) * f - f * (e * f - f * e) = -(2 • f))
    (hnil : ∀ v, ∃ n : ℕ, (e ^ n) v = 0 ∧ (f ^ n) v = 0) (w : K) (m : ℤ)
    (hw : (e * f - f * e) w = m • w) :
    ∃ s : Finset K, w ∈ AddSubgroup.closure (s : Set K) ∧
      ∀ x ∈ s, e x ∈ AddSubgroup.closure (s : Set K) ∧ f x ∈ AddSubgroup.closure (s : Set K) := by
  classical
  choose N hN using hnil
  set B := N w
  set A := (Finset.range B).sup fun b => N ((e ^ b) w)
  let g : ℕ × ℕ → K := fun p => (f ^ p.1) ((e ^ p.2) w)
  let s : Finset K := (Finset.range (A + 1) ×ˢ Finset.range B).image g
  have hzeroE : ∀ b, B ≤ b → (e ^ b) w = 0 := fun b hb => by
    rw [← Nat.sub_add_cancel hb, pow_add, addEnd_mul_apply, (hN w).1, map_zero]
  have hzeroF : ∀ a b, b < B → A < a → (f ^ a) ((e ^ b) w) = 0 := fun a b hb ha => by
    have : N ((e ^ b) w) ≤ a :=
      (Finset.le_sup (f := fun b => N ((e ^ b) w)) (Finset.mem_range.2 hb)).trans ha.le
    rw [← Nat.sub_add_cancel this, pow_add, addEnd_mul_apply, (hN _).2, map_zero]
  have gen : ∀ a b, g (a, b) ∈ AddSubgroup.closure (s : Set K) := fun a b => by
    by_cases hb : b < B
    · by_cases ha : a ≤ A
      · exact AddSubgroup.subset_closure (Finset.mem_image.2
          ⟨(a, b), Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 hb⟩,
            rfl⟩)
      · rw [show g (a, b) = 0 from hzeroF a b hb (by omega)]
        exact zero_mem _
    · have : (e ^ b) w = 0 := hzeroE b (by omega)
      rw [show g (a, b) = 0 by simp only [g, this, map_zero]]
      exact zero_mem _
  have hp1 : ∀ (n : ℕ) y, f ((f ^ n) y) = (f ^ (n + 1)) y := fun n y => by
    rw [pow_succ', addEnd_mul_apply]
  have hq : ∀ (n : ℕ) y, e ((e ^ n) y) = (e ^ (n + 1)) y := fun n y => by
    rw [pow_succ', addEnd_mul_apply]
  have h0 : ∀ y, (f ^ 0) y = y := fun y => by rw [pow_zero]; rfl
  refine ⟨s, by simpa [g, h0] using gen 0 0, fun x hx => ?_⟩
  obtain ⟨⟨a, b⟩, -, rfl⟩ := Finset.mem_image.1 hx
  refine ⟨?_, ?_⟩
  · cases a with
    | zero =>
      show e ((f ^ 0) ((e ^ b) w)) ∈ _
      rw [h0, hq, ← h0 ((e ^ (b + 1)) w)]
      exact gen 0 (b + 1)
    | succ a =>
      obtain ⟨c, hc⟩ := e_f_pow_succ hhf ((e ^ b) w) (m + 2 * b)
        (by simpa [h0] using h_pow_f_pow_e hhe hhf w m hw 0 b) a
      show e ((f ^ (a + 1)) ((e ^ b) w)) ∈ _
      rw [hc, hq]
      exact add_mem (gen (a + 1) (b + 1)) (zsmul_mem (gen a b) c)
  · show f ((f ^ a) ((e ^ b) w)) ∈ _
    rw [hp1]
    exact gen (a + 1) b

theorem addEnd_lie {K : Type*} [AddCommGroup K] (x y : AddMonoid.End K) :
    ⁅x, y⁆ = x * y - y * x := Ring.lie_def x y

theorem map_ad_pow {I K : Type*} [AddCommGroup K]
    (ψ : @LieHom ℤ (FreeLieAlgebra ℤ (CartanMatrix.Generators I)) (AddMonoid.End K)
      _ _ (FreeLieAlgebra.instLieAlgebra ℤ _) _ _)
    (x y : FreeLieAlgebra ℤ (CartanMatrix.Generators I)) (n : ℕ) :
    ψ ((@LieAlgebra.ad ℤ _ _ _ (FreeLieAlgebra.instLieAlgebra ℤ _) x ^ n) y) =
      (fun z => ψ x * z - z * ψ x)^[n] (ψ y) := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply, ih, LieAlgebra.ad_apply, LieHom.map_lie, addEnd_lie,
      Function.iterate_succ_apply]

def liftToLie {I K : Type*} [DecidableEq I] [AddCommGroup K] (C : Matrix I I ℤ)
    (ψ : FreeLieAlgebra ℤ (CartanMatrix.Generators I) →ₗ⁅ℤ⁆ AddMonoid.End K)
    (h : CartanMatrix.Relations.toSet ℤ C ⊆ ψ.ker) :
    Matrix.ToLieAlgebra ℤ C →ₗ⁅ℤ⁆ AddMonoid.End K :=
  { (CartanMatrix.Relations.toIdeal ℤ C).toSubmodule.liftQ ψ.toLinearMap (by
      intro x hx
      have : CartanMatrix.Relations.toIdeal ℤ C ≤ ψ.ker := LieSubmodule.lieSpan_le.2 h
      exact (LieHom.mem_ker (f := ψ)).1 (this hx)) with
    map_lie' := by
      rintro ⟨x⟩ ⟨y⟩
      exact ψ.map_lie x y }

def locFinSubgroup {K : Type*} [AddCommGroup K] (e f : AddMonoid.End K) : AddSubgroup K where
  carrier := {v | ∃ s : Finset K, v ∈ AddSubgroup.closure (s : Set K) ∧
      ∀ x ∈ s, e x ∈ AddSubgroup.closure (s : Set K) ∧ f x ∈ AddSubgroup.closure (s : Set K)}
  zero_mem' := ⟨∅, zero_mem _, by simp⟩
  add_mem' := by
    classical
    rintro v w ⟨s, hv, hs⟩ ⟨t, hw, ht⟩
    have h1 := AddSubgroup.closure_mono
      (Finset.coe_subset.2 (Finset.subset_union_left : s ⊆ s ∪ t))
    have h2 := AddSubgroup.closure_mono
      (Finset.coe_subset.2 (Finset.subset_union_right : t ⊆ s ∪ t))
    refine ⟨s ∪ t, add_mem (h1 hv) (h2 hw), fun x hx => ?_⟩
    rcases Finset.mem_union.1 hx with hx | hx
    exacts [⟨h1 (hs x hx).1, h1 (hs x hx).2⟩, ⟨h2 (ht x hx).1, h2 (ht x hx).2⟩]
  neg_mem' := by
    rintro v ⟨s, hv, hs⟩
    exact ⟨s, neg_mem hv, hs⟩

theorem slTwo_rels_of_sq_eq_zero {K : Type*} [AddCommGroup K] {e f : AddMonoid.End K}
    (hee : e * e = 0) (hff : f * f = 0) (hefe : e * f * e = e) (hfef : f * e * f = f) :
    (e * f - f * e) * e - e * (e * f - f * e) = 2 • e ∧
      (e * f - f * e) * f - f * (e * f - f * e) = -(2 • f) := by
  have h1 : f * e * e = 0 := by rw [mul_assoc, hee, mul_zero]
  have h2 : e * (e * f) = 0 := by rw [← mul_assoc, hee, zero_mul]
  have h3 : e * f * f = 0 := by rw [mul_assoc, hff, mul_zero]
  have h4 : f * (f * e) = 0 := by rw [← mul_assoc, hff, zero_mul]
  constructor
  · rw [sub_mul, mul_sub, h1, h2, ← mul_assoc, hefe, two_nsmul]; abel
  · rw [sub_mul, mul_sub, h3, h4, ← mul_assoc, hfef, two_nsmul]; abel

theorem exists_fg_stable_of_sq_eq_zero {K : Type*} [AddCommGroup K] {e f : AddMonoid.End K}
    (hee : e * e = 0) (hff : f * f = 0) (hefe : e * f * e = e) (hfef : f * e * f = f) (v : K) :
    ∃ W : AddSubgroup K, W.FG ∧ v ∈ W ∧ ∀ w ∈ W, e w ∈ W ∧ f w ∈ W := by
  classical
  have ee : ∀ x, e (e x) = 0 := fun x => congrArg (· x) hee
  have ff : ∀ x, f (f x) = 0 := fun x => congrArg (· x) hff
  have efe : ∀ x, e (f (e x)) = e x := fun x => congrArg (· x) hefe
  have fef : ∀ x, f (e (f x)) = f x := fun x => congrArg (· x) hfef
  let s : Finset K := {v, e v, f v, e (f v), f (e v)}
  refine ⟨AddSubgroup.closure s, ⟨s, rfl⟩, AddSubgroup.subset_closure (by simp [s]), ?_⟩
  have key : ∀ g : AddMonoid.End K, (∀ x ∈ s, g x ∈ AddSubgroup.closure (s : Set K)) →
      ∀ w ∈ AddSubgroup.closure (s : Set K), g w ∈ AddSubgroup.closure (s : Set K) :=
    fun g hg w hw => (AddSubgroup.closure_le
      ((AddSubgroup.closure (s : Set K)).comap (g : K →+ K))).2 (fun x hx => hg x hx) hw
  have mem : ∀ x ∈ s, x ∈ AddSubgroup.closure (s : Set K) := fun x hx =>
    AddSubgroup.subset_closure hx
  intro w hw
  refine ⟨key e (fun x hx => ?_) w hw, key f (fun x hx => ?_) w hw⟩ <;>
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx <;>
    rcases hx with rfl | rfl | rfl | rfl | rfl <;>
    (try simp only [ee, ff, efe, fef]) <;>
    first | exact AddSubgroup.zero_mem _ | exact mem _ (by simp [s])

section Extension

theorem isIso_ofLE_of_le {C : Type*} [Category C] {A : C} {X Y : Subobject A} (h : X ≤ Y)
    (h' : Y ≤ X) : IsIso (Subobject.ofLE X Y h) :=
  ⟨Subobject.ofLE Y X h', by simp, by simp⟩

variable {C : Type*} [Category C] [Abelian C] {S : ShortComplex C}

def extComplex (B : Subobject S.X₂) : ShortComplex C :=
  ShortComplex.mk (kernel.ι (B.arrow ≫ S.g)) (factorThruImageSubobject (B.arrow ≫ S.g))
    (by rw [← cancel_mono (imageSubobject (B.arrow ≫ S.g)).arrow, Category.assoc,
      imageSubobject_arrow_comp, kernel.condition, zero_comp])

theorem extComplex_shortExact (B : Subobject S.X₂) : (extComplex B).ShortExact := by
  have : Mono (extComplex B).f := inferInstanceAs (Mono (kernel.ι (B.arrow ≫ S.g)))
  have : Epi (extComplex B).g := inferInstanceAs (Epi (factorThruImageSubobject (B.arrow ≫ S.g)))
  refine { exact := ShortComplex.exact_of_f_is_kernel _ ?_ }
  have hg : ∀ {W : C} (k : W ⟶ (B : C)), k ≫ factorThruImageSubobject (B.arrow ≫ S.g) = 0 →
      k ≫ B.arrow ≫ S.g = 0 := fun k hk => by
    rw [← imageSubobject_arrow_comp (B.arrow ≫ S.g), ← Category.assoc, hk, zero_comp]
  exact KernelFork.IsLimit.ofι _ _ (fun k hk => kernel.lift _ k (hg k hk))
    (fun k hk => kernel.lift_ι _ _ _) (fun k hk m hm =>
      (cancel_mono (kernel.ι (B.arrow ≫ S.g))).1 (hm.trans (kernel.lift_ι _ _ _).symm))

variable (hS : S.ShortExact)

include hS

def extKerι (B : Subobject S.X₂) : kernel (B.arrow ≫ S.g) ⟶ S.X₁ :=
  have := hS.mono_f
  hS.exact.lift (kernel.ι (B.arrow ≫ S.g) ≫ B.arrow) (by rw [Category.assoc, kernel.condition])

theorem extKerι_f (B : Subobject S.X₂) :
    extKerι hS B ≫ S.f = kernel.ι (B.arrow ≫ S.g) ≫ B.arrow :=
  have := hS.mono_f
  hS.exact.lift_f _ _

instance (B : Subobject S.X₂) : Mono (extKerι hS B) :=
  mono_of_mono_fac (extKerι_f hS B)

def extPair (B : Subobject S.X₂) : Subobject S.X₁ × Subobject S.X₃ :=
  (Subobject.mk (extKerι hS B), imageSubobject (B.arrow ≫ S.g))

def extKerMap {B B' : Subobject S.X₂} (h : B ≤ B') :
    kernel (B.arrow ≫ S.g) ⟶ kernel (B'.arrow ≫ S.g) :=
  kernel.map _ _ (Subobject.ofLE B B' h) (𝟙 _)
    (by rw [Category.comp_id, ← Category.assoc, Subobject.ofLE_arrow])

theorem extKerMap_comp {B B' : Subobject S.X₂} (h : B ≤ B') :
    extKerMap h ≫ extKerι hS B' = extKerι hS B := by
  have := hS.mono_f
  rw [← cancel_mono S.f, Category.assoc, extKerι_f, extKerι_f, extKerMap, kernel.lift_ι_assoc,
    Category.assoc, Subobject.ofLE_arrow]

theorem extPair_mono : Monotone (extPair hS) := by
  intro B B' h
  refine ⟨Subobject.mk_le_mk_of_comm (extKerMap h) (extKerMap_comp hS h), ?_⟩
  change imageSubobject (B.arrow ≫ S.g) ≤ imageSubobject (B'.arrow ≫ S.g)
  rw [← Subobject.ofLE_arrow h, Category.assoc]
  exact imageSubobject_comp_le _ _

theorem extPair_injective_of_le {B B' : Subobject S.X₂} (h : B ≤ B')
    (he : extPair hS B = extPair hS B') : B = B' := by
  have hle₂ : imageSubobject (B.arrow ≫ S.g) ≤ imageSubobject (B'.arrow ≫ S.g) :=
    (extPair_mono hS h).2
  have he₂ : imageSubobject (B.arrow ≫ S.g) = imageSubobject (B'.arrow ≫ S.g) :=
    congrArg Prod.snd he
  let φ : extComplex B ⟶ extComplex B' :=
    { τ₁ := extKerMap h
      τ₂ := Subobject.ofLE B B' h
      τ₃ := Subobject.ofLE _ _ hle₂
      comm₁₂ := by
        change extKerMap h ≫ kernel.ι _ = kernel.ι _ ≫ Subobject.ofLE B B' h
        rw [extKerMap, kernel.lift_ι]
      comm₂₃ := by
        change Subobject.ofLE B B' h ≫ factorThruImageSubobject (B'.arrow ≫ S.g) =
          factorThruImageSubobject (B.arrow ≫ S.g) ≫ Subobject.ofLE _ _ hle₂
        rw [← cancel_mono (imageSubobject (B'.arrow ≫ S.g)).arrow, Category.assoc,
          Category.assoc, imageSubobject_arrow_comp, Subobject.ofLE_arrow,
          imageSubobject_arrow_comp, ← Category.assoc, Subobject.ofLE_arrow] }
  have h₃ : IsIso φ.τ₃ := isIso_ofLE_of_le hle₂ he₂.ge
  have h₁ : IsIso φ.τ₁ := by
    have he₁ : Subobject.mk (extKerι hS B) = Subobject.mk (extKerι hS B') :=
      congrArg Prod.fst he
    have : extKerMap h = (Subobject.isoOfMkEqMk _ _ he₁).hom := by
      rw [← cancel_mono (extKerι hS B')]
      exact (extKerMap_comp hS h).trans (Subobject.ofMkLEMk_comp he₁.le).symm
    change IsIso (extKerMap h)
    rw [this]
    infer_instance
  have : IsIso (Subobject.ofLE B B' h) :=
    ShortComplex.isIso₂_of_shortExact_of_isIso₁₃ φ (extComplex_shortExact B)
      (extComplex_shortExact B')
  exact Subobject.eq_of_comm (asIso (Subobject.ofLE B B' h)) (Subobject.ofLE_arrow _)

theorem extPair_strictMono : StrictMono (extPair hS) := fun _ _ h =>
  lt_of_le_of_ne (extPair_mono hS h.le) fun he => h.ne (extPair_injective_of_le hS h.le he)

theorem isArtinianObject_of_shortExact [IsArtinianObject S.X₁] [IsArtinianObject S.X₃] :
    IsArtinianObject S.X₂ :=
  (isArtinianObject.is_iff _).2 (extPair_strictMono hS).wellFoundedLT

theorem isNoetherianObject_of_shortExact [IsNoetherianObject S.X₁] [IsNoetherianObject S.X₃] :
    IsNoetherianObject S.X₂ :=
  (isNoetherianObject.is_iff _).2 (extPair_strictMono hS).wellFoundedGT

end Extension

section JordanHolder

variable {C : Type*} [Category C] [Abelian C]

theorem isArtinianObject_and_isNoetherianObject_of_simple (X : C) [Simple X] :
    IsArtinianObject X ∧ IsNoetherianObject X := by
  classical
  have := (simple_iff_subobject_isSimpleOrder X).1 inferInstance
  have : Finite (Subobject X) := Finite.of_equiv _ IsSimpleOrder.equivBool.symm
  exact ⟨(isArtinianObject.is_iff X).2 (inferInstance : WellFoundedLT (Subobject X)),
    (isNoetherianObject.is_iff X).2 (inferInstance : WellFoundedGT (Subobject X))⟩

theorem isArtinianObject_and_isNoetherianObject_of_jordanHolderSeries {X : C}
    (s : JordanHolderSeries X) : IsArtinianObject X ∧ IsNoetherianObject X := by
  have key : ∀ i : Fin (s.length + 1),
      IsArtinianObject (s.toRelSeries i : C) ∧ IsNoetherianObject (s.toRelSeries i : C) := by
    intro i
    induction i using Fin.induction with
    | zero =>
      have h0 : s.toRelSeries 0 = ⊥ := s.head_eq_bot
      have hz : IsZero (s.toRelSeries 0 : C) := by
        rw [h0]
        exact (isZero_zero C).of_iso Subobject.botCoeIsoZero
      exact ⟨isArtinianObject_of_isZero hz, isNoetherianObject_of_isZero hz⟩
    | succ i ih =>
      obtain ⟨hle, hsimple⟩ := s.step i
      obtain ⟨ha, hn⟩ := ih
      obtain ⟨ha₃, hn₃⟩ := isArtinianObject_and_isNoetherianObject_of_simple
        (cokernel (Subobject.ofLE _ _ hle))
      have hS : (ShortComplex.mk (Subobject.ofLE _ _ hle) (cokernel.π _)
          (cokernel.condition _)).ShortExact := { exact := ShortComplex.exact_cokernel _ }
      exact ⟨isArtinianObject_of_shortExact hS, isNoetherianObject_of_shortExact hS⟩
  obtain ⟨ha, hn⟩ := key (Fin.last _)
  have hl : s.toRelSeries (Fin.last _) = ⊤ := s.last_eq_top
  rw [hl] at ha hn
  exact ⟨isArtinianObject_of_mono (inv (⊤ : Subobject X).arrow),
    isNoetherianObject_of_mono (inv (⊤ : Subobject X).arrow)⟩

end JordanHolder

section Hecke

variable {k : Type*} [Field k] {V : Type*} [Category V] [Preadditive V] [Linear k V] {E : V ⥤ V}

omit [Preadditive V] in
theorem heckeX_two_zero (X : E ⟶ E) : heckeX X 2 0 = DegenerateAffineHecke.endX₁ X := by
  rfl

omit [Preadditive V] in
theorem heckeT_three_zero (T : E ⋙ E ⟶ E ⋙ E) :
    heckeT T 3 0 = (Functor.whiskerRight T E : (E ⋙ E) ⋙ E ⟶ (E ⋙ E) ⋙ E) := by
  rfl

theorem not_isHeckeAction_affine_one (X : E ⟶ E) (T : E ⋙ E ⟶ E ⋙ E) :
    ¬ IsHeckeAction (.affine (1 : k)) X T := fun h => h.2.1 rfl

theorem not_isHeckeAction_affine_zero (X : E ⟶ E) (T : E ⋙ E ⟶ E ⋙ E) :
    ¬ IsHeckeAction (.affine (0 : k)) X T := fun h => h.1 rfl

end Hecke

theorem isAffineHeckeFamily_two :
    IsAffineHeckeFamily (k := ℚ) (2 : ℚ) (n := 2) ![1, 2] (fun _ => (2 : ℚ)) := by
  refine ⟨fun a => ?_, fun a b => mul_comm _ _, fun _ => by norm_num, fun i j h => ?_,
    fun i j h => ?_, fun i => ?_, fun _ _ _ _ => mul_comm _ _⟩
  · fin_cases a <;> norm_num
  · have := j.2; omega
  · have := j.2; omega
  · fin_cases i; norm_num [QuiverHecke.lft, QuiverHecke.rgt]

theorem not_isAffineHeckeFamily_one :
    ¬ IsAffineHeckeFamily (k := ℚ) (2 : ℚ) (n := 2) ![1, 2] (fun _ => (1 : ℚ)) := by
  rintro ⟨-, -, h, -⟩
  have := h ⟨0, by norm_num⟩
  norm_num at this

section FiniteLength

variable {k : Type*} [Field k] {V : Type*} [Category V] [Abelian V] [Linear k V]

theorem isFiniteLengthLinear_finiteLength (h : IsFiniteLengthLinear k V) (M : V) :
    IsArtinianObject M ∧ IsNoetherianObject M := h.1 M

theorem isFiniteLengthLinear_exists_smul (h : IsFiniteLengthLinear k V) (S : V) [Simple S]
    (f : S ⟶ S) : ∃ c : k, f = c • 𝟙 S := (h.2 S f).exists

end FiniteLength

theorem not_isFiniteLengthLinear_moduleCat : ¬ IsFiniteLengthLinear ℚ (ModuleCat.{0} ℚ) := by
  intro h
  have := (h.1 (ModuleCat.of ℚ (ℕ →₀ ℚ))).2
  have : WellFoundedGT (Submodule ℚ (ℕ →₀ ℚ)) :=
    (ModuleCat.subobjectModule (ModuleCat.of ℚ (ℕ →₀ ℚ))).symm.toOrderEmbedding.wellFoundedGT
  have : IsNoetherian ℚ (ℕ →₀ ℚ) := isNoetherian_iff'.2 this
  have : Finite ℕ := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℚ))
  exact not_finite ℕ

theorem isFiniteLengthLinear_of_finiteLengthCat {k : Type*} [Field k] (𝒱 : FiniteLengthCat k) :
    IsFiniteLengthLinear k 𝒱.carrier :=
  ⟨fun M => isArtinianObject_and_isNoetherianObject_of_jordanHolderSeries
      (IsJordanHolderCategory.nonempty_jordanHolderSeries M).some,
    fun S _ f => 𝒱.endo_simple S f⟩

section NilModel

open ZeroObject

variable (k : Type) [Field k]

abbrev PolyRep : Type 1 := Action (FGModuleCat.{0} k) (Multiplicative ℕ)

variable {k}

def PolyRep.xEnd (M : PolyRep k) : End M where
  hom := M.ρ (Multiplicative.ofAdd 1)
  comm g := by
    rw [← End.mul_def, ← End.mul_def, ← map_mul, ← map_mul, mul_comm]

@[reassoc]
theorem PolyRep.comm_xEnd {M N : PolyRep k} (f : M ⟶ N) : f ≫ N.xEnd = M.xEnd ≫ f := by
  ext : 1
  exact (f.comm (Multiplicative.ofAdd 1)).symm

theorem PolyRep.comm_xEnd_pow {M N : PolyRep k} (f : M ⟶ N) (n : ℕ) :
    f ≫ (N.xEnd ^ n : End N) = (M.xEnd ^ n : End M) ≫ f := by
  induction n with
  | zero => rw [pow_zero, pow_zero, End.one_def, End.one_def, Category.comp_id, Category.id_comp]
  | succ n ih =>
    rw [pow_succ, pow_succ, End.mul_def, End.mul_def, ← Category.assoc, comm_xEnd,
      Category.assoc, ih, Category.assoc]

variable (k) in
def isNilRep : ObjectProperty (PolyRep k) := fun M => IsNilpotent M.xEnd

instance : (isNilRep k).IsClosedUnderSubobjects where
  prop_of_mono {X Y} f _ := by
    rintro ⟨n, hn⟩
    refine ⟨n, (cancel_mono f).1 ?_⟩
    rw [zero_comp, ← PolyRep.comm_xEnd_pow, hn, comp_zero]

instance : (isNilRep k).IsClosedUnderQuotients where
  prop_of_epi {X Y} f _ := by
    rintro ⟨n, hn⟩
    refine ⟨n, (cancel_epi f).1 ?_⟩
    rw [comp_zero, PolyRep.comm_xEnd_pow, hn, zero_comp]

instance : (isNilRep k).ContainsZero where
  exists_zero := ⟨0, isZero_zero _, 1, (isZero_zero _).eq_of_src _ _⟩

instance : (isNilRep k).IsClosedUnderBinaryProducts where
  limitsOfShape_le := by
    rintro X ⟨p, hp⟩
    obtain ⟨a, ha⟩ := hp ⟨.left⟩
    obtain ⟨b, hb⟩ := hp ⟨.right⟩
    refine ⟨a + b, p.isLimit.hom_ext fun ⟨j⟩ => ?_⟩
    rw [zero_comp]
    erw [← PolyRep.comm_xEnd_pow]
    cases j
    · rw [pow_add, ha, zero_mul, comp_zero]
    · rw [pow_add, hb, mul_zero, comp_zero]

instance : (isNilRep k).IsClosedUnderFiniteProducts := .mk'

variable (k) in
abbrev NilMod : Type 1 := (isNilRep k).FullSubcategory

variable (k) in
abbrev NilPair : Type 1 := Discrete Bool ⥤ NilMod k

variable (k) in
abbrev nilU : NilMod k ⥤ ModuleCat.{0} k :=
  (isNilRep k).ι ⋙ Action.forget _ _ ⋙ forget₂ (FGModuleCat.{0} k) (ModuleCat.{0} k)

instance (M : NilMod k) : Module.Finite k ((nilU k).obj M) := M.obj.V.property

instance : (nilU k).PreservesMonomorphisms := by
  have := (isNilRep k).preservesMonomorphisms_ι_of_isNormalEpiCategory
  infer_instance

instance : (nilU k).PreservesEpimorphisms := by
  have := (isNilRep k).preservesEpimorphisms_ι_of_isNormalMonoCategory
  infer_instance

instance : (Action.forget (FGModuleCat.{0} k) (Multiplicative ℕ)).ReflectsIsomorphisms where
  reflects f h := by
    have : IsIso f.hom := h
    exact Action.isIso_of_hom_isIso f

instance : (nilU k).ReflectsIsomorphisms := by infer_instance
instance : (nilU k).Faithful := by infer_instance

theorem nilMod_isZero_zero : IsZero (0 : NilMod k) := isZero_zero _

def nilPick (x y : NilMod k) : Bool → NilMod k
  | false => x
  | true => y

theorem nilPair_hom_ext {M N : NilPair k} {f g : M ⟶ N} (h0 : f.app ⟨false⟩ = g.app ⟨false⟩)
    (h1 : f.app ⟨true⟩ = g.app ⟨true⟩) : f = g :=
  NatTrans.ext (funext fun ⟨b⟩ => by cases b; exacts [h0, h1])

variable (k) in
def nilInT : NilMod k ⥤ NilPair k where
  obj X := Discrete.functor (nilPick 0 X)
  map f := Discrete.natTrans fun
    | ⟨false⟩ => (0 : (0 : NilMod k) ⟶ 0)
    | ⟨true⟩ => f
  map_id _ := nilPair_hom_ext (nilMod_isZero_zero.eq_of_src _ _) rfl
  map_comp _ _ := nilPair_hom_ext (nilMod_isZero_zero.eq_of_src _ _) rfl

variable (k) in
def nilInF : NilMod k ⥤ NilPair k where
  obj X := Discrete.functor (nilPick X 0)
  map f := Discrete.natTrans fun
    | ⟨false⟩ => f
    | ⟨true⟩ => (0 : (0 : NilMod k) ⟶ 0)
  map_id _ := nilPair_hom_ext rfl (nilMod_isZero_zero.eq_of_src _ _)
  map_comp _ _ := nilPair_hom_ext rfl (nilMod_isZero_zero.eq_of_src _ _)

variable (k) in
abbrev nilEvF : NilPair k ⥤ NilMod k := (evaluation _ _).obj ⟨false⟩

variable (k) in
abbrev nilEvT : NilPair k ⥤ NilMod k := (evaluation _ _).obj ⟨true⟩

def nilInTDesc {X : NilMod k} {M : NilPair k} (f : X ⟶ M.obj ⟨true⟩) : (nilInT k).obj X ⟶ M :=
  Discrete.natTrans fun
    | ⟨false⟩ => (0 : (0 : NilMod k) ⟶ _)
    | ⟨true⟩ => f

def nilInTLift {X : NilMod k} {M : NilPair k} (f : M.obj ⟨true⟩ ⟶ X) : M ⟶ (nilInT k).obj X :=
  Discrete.natTrans fun
    | ⟨false⟩ => (0 : _ ⟶ (0 : NilMod k))
    | ⟨true⟩ => f

def nilInFDesc {X : NilMod k} {M : NilPair k} (f : X ⟶ M.obj ⟨false⟩) : (nilInF k).obj X ⟶ M :=
  Discrete.natTrans fun
    | ⟨false⟩ => f
    | ⟨true⟩ => (0 : (0 : NilMod k) ⟶ _)

def nilInFLift {X : NilMod k} {M : NilPair k} (f : M.obj ⟨false⟩ ⟶ X) : M ⟶ (nilInF k).obj X :=
  Discrete.natTrans fun
    | ⟨false⟩ => f
    | ⟨true⟩ => (0 : _ ⟶ (0 : NilMod k))

variable (k) in
def nilInTAdj : nilInT k ⊣ nilEvT k := Adjunction.mkOfUnitCounit
  { unit := 𝟙 _
    counit :=
      { app M := nilInTDesc (𝟙 _)
        naturality M N f := nilPair_hom_ext (nilMod_isZero_zero.eq_of_src _ _)
          (by simp [nilInTDesc, nilInT]; rfl) }
    left_triangle := by
      ext X : 2
      exact nilPair_hom_ext (nilMod_isZero_zero.eq_of_src _ _) (by simp [nilInTDesc, nilInT]; rfl)
    right_triangle := by ext M : 2; simp [nilInTDesc]; rfl }

variable (k) in
def nilEvTAdj : nilEvT k ⊣ nilInT k := Adjunction.mkOfUnitCounit
  { unit :=
      { app M := nilInTLift (𝟙 _)
        naturality M N f := nilPair_hom_ext (nilMod_isZero_zero.eq_of_tgt _ _)
          (by simp [nilInTLift, nilInT]; rfl) }
    counit := 𝟙 _
    left_triangle := by ext M : 2; simp [nilInTLift]; rfl
    right_triangle := by
      ext X : 2
      exact nilPair_hom_ext (nilMod_isZero_zero.eq_of_tgt _ _) (by simp [nilInTLift, nilInT]; rfl) }

variable (k) in
def nilInFAdj : nilInF k ⊣ nilEvF k := Adjunction.mkOfUnitCounit
  { unit := 𝟙 _
    counit :=
      { app M := nilInFDesc (𝟙 _)
        naturality M N f := nilPair_hom_ext (by simp [nilInFDesc, nilInF]; rfl)
          (nilMod_isZero_zero.eq_of_src _ _) }
    left_triangle := by
      ext X : 2
      exact nilPair_hom_ext (by simp [nilInFDesc, nilInF]; rfl) (nilMod_isZero_zero.eq_of_src _ _)
    right_triangle := by ext M : 2; simp [nilInFDesc]; rfl }

variable (k) in
def nilEvFAdj : nilEvF k ⊣ nilInF k := Adjunction.mkOfUnitCounit
  { unit :=
      { app M := nilInFLift (𝟙 _)
        naturality M N f := nilPair_hom_ext (by simp [nilInFLift, nilInF]; rfl)
          (nilMod_isZero_zero.eq_of_tgt _ _) }
    counit := 𝟙 _
    left_triangle := by ext M : 2; simp [nilInFLift]; rfl
    right_triangle := by
      ext X : 2
      exact nilPair_hom_ext (by simp [nilInFLift, nilInF]; rfl) (nilMod_isZero_zero.eq_of_tgt _ _) }

variable (k) in
def nilE : NilPair k ⥤ NilPair k := nilEvF k ⋙ nilInT k

variable (k) in
def nilF : NilPair k ⥤ NilPair k := nilEvT k ⋙ nilInF k

variable (k) in
def nilAdj : nilE k ⊣ nilF k := (nilEvFAdj k).comp (nilInTAdj k)

variable (k) in
def nilAdj' : nilF k ⊣ nilE k := (nilEvTAdj k).comp (nilInFAdj k)

instance : (nilE k).IsLeftAdjoint := (nilAdj k).isLeftAdjoint
instance : (nilE k).IsRightAdjoint := (nilAdj' k).isRightAdjoint
instance : (nilF k).IsLeftAdjoint := (nilAdj' k).isLeftAdjoint
instance : (nilF k).IsRightAdjoint := (nilAdj k).isRightAdjoint

instance : (nilE k).Additive where
  map_add := nilPair_hom_ext (nilMod_isZero_zero.eq_of_src _ _) rfl
instance : (nilF k).Additive where
  map_add := nilPair_hom_ext rfl (nilMod_isZero_zero.eq_of_src _ _)
instance : (nilE k).Linear k where
  map_smul _ _ := nilPair_hom_ext (nilMod_isZero_zero.eq_of_src _ _) rfl
instance : (nilF k).Linear k where
  map_smul _ _ := nilPair_hom_ext rfl (nilMod_isZero_zero.eq_of_src _ _)

theorem nil_isZero_inT {X : NilMod k} (h : IsZero X) : IsZero ((nilInT k).obj X) :=
  Functor.isZero _ fun ⟨b⟩ => by cases b; exacts [nilMod_isZero_zero, h]

theorem nil_isZero_inF {X : NilMod k} (h : IsZero X) : IsZero ((nilInF k).obj X) :=
  Functor.isZero _ fun ⟨b⟩ => by cases b; exacts [h, nilMod_isZero_zero]

def nilDim (M : NilPair k) : ℕ :=
  Module.finrank k ((nilU k).obj (M.obj ⟨false⟩)) + Module.finrank k ((nilU k).obj (M.obj ⟨true⟩))

theorem nilU_injective {X Y : NilMod k} (f : X ⟶ Y) [Mono f] :
    Function.Injective ((nilU k).map f).hom :=
  (ModuleCat.mono_iff_injective _).1 inferInstance

theorem nilU_surjective {X Y : NilMod k} (f : X ⟶ Y) [Epi f] :
    Function.Surjective ((nilU k).map f).hom :=
  (ModuleCat.epi_iff_surjective _).1 inferInstance

theorem nilMod_isIso {X Y : NilMod k} (f : X ⟶ Y) (h : Function.Bijective ((nilU k).map f).hom) :
    IsIso f := by
  have : IsIso ((nilU k).map f) := (LinearEquiv.ofBijective _ h).toModuleIso.isIso_hom
  exact isIso_of_reflects_iso f (nilU k)

theorem nilMod_finrank_le {X Y : NilMod k} (f : X ⟶ Y) [Mono f] :
    Module.finrank k ((nilU k).obj X) ≤ Module.finrank k ((nilU k).obj Y) :=
  LinearMap.finrank_le_finrank_of_injective (nilU_injective f)

theorem nilMod_isIso_of_le {X Y : NilMod k} (f : X ⟶ Y) [Mono f]
    (h : Module.finrank k ((nilU k).obj Y) ≤ Module.finrank k ((nilU k).obj X)) : IsIso f :=
  nilMod_isIso f ⟨nilU_injective f, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (le_antisymm (nilMod_finrank_le f) h)).1 (nilU_injective f)⟩

theorem nilDim_le {A B : NilPair k} (f : A ⟶ B) [Mono f] : nilDim A ≤ nilDim B := by
  have := (NatTrans.mono_iff_mono_app' (η := f)).1 inferInstance
  exact add_le_add (nilMod_finrank_le (f.app _)) (nilMod_finrank_le (f.app _))

theorem nilPair_isIso_of_dim_le {A B : NilPair k} (f : A ⟶ B) [Mono f] (h : nilDim B ≤ nilDim A) :
    IsIso f := by
  have := (NatTrans.mono_iff_mono_app' (η := f)).1 inferInstance
  have h0 := nilMod_finrank_le (f.app ⟨false⟩)
  have h1 := nilMod_finrank_le (f.app ⟨true⟩)
  unfold nilDim at h
  have : ∀ b, IsIso (f.app b) := fun ⟨b⟩ => by
    cases b
    exacts [nilMod_isIso_of_le _ (by omega), nilMod_isIso_of_le _ (by omega)]
  exact NatIso.isIso_of_isIso_app f

theorem nilDim_strictMono (M : NilPair k) :
    StrictMono fun A : Subobject M => nilDim (A : NilPair k) := by
  intro A B hAB
  refine lt_of_le_of_ne (nilDim_le (Subobject.ofLE A B hAB.le)) fun h => hAB.ne ?_
  have := nilPair_isIso_of_dim_le (Subobject.ofLE A B hAB.le) h.ge
  exact Subobject.eq_of_comm (asIso (Subobject.ofLE A B hAB.le)) (Subobject.ofLE_arrow _)

theorem nilPair_isArtinianObject (M : NilPair k) : IsArtinianObject M :=
  ⟨(nilDim_strictMono M).wellFoundedLT⟩

theorem nilPair_isNoetherianObject (M : NilPair k) : IsNoetherianObject M := by
  let g : Subobject M → Fin (nilDim M + 1) := fun A =>
    ⟨nilDim (A : NilPair k), Nat.lt_succ_of_le (nilDim_le (A.arrow))⟩
  have : StrictMono g := fun A B h => nilDim_strictMono M h
  exact ⟨this.wellFoundedGT⟩

variable (k) in
def nilXNat : 𝟭 (NilMod k) ⟶ 𝟭 (NilMod k) where
  app N := ObjectProperty.homMk N.obj.xEnd
  naturality _ _ f := ObjectProperty.hom_ext _ (PolyRep.comm_xEnd f.hom)

theorem nilXNat_isNilpotent (N : NilMod k) :
    IsNilpotent (show End N from (nilXNat k).app N) := by
  obtain ⟨n, hn⟩ := N.property
  refine ⟨n, (isNilRep k).ι.map_injective ?_⟩
  rw [Functor.map_zero]
  exact (((isNilRep k).ι.mapEnd N).map_pow _ n).trans hn

theorem nilXNat_app_eq_zero (S : NilPair k) [Simple S] (b : Discrete Bool) :
    (nilXNat k).app (S.obj b) = 0 := by
  by_contra hne
  have hS : (Functor.whiskerLeft S (nilXNat k) : S ⟶ S) ≠ 0 := fun h =>
    hne (congrArg (fun g => g.app b) h)
  have := isIso_of_hom_simple (X := S) (Y := S)
    (f := (Functor.whiskerLeft S (nilXNat k) : S ⟶ S)) hS
  refine Simple.not_isZero S (Functor.isZero _ fun b' => ?_)
  have : IsIso ((nilXNat k).app (S.obj b')) :=
    inferInstanceAs (IsIso ((Functor.whiskerLeft S (nilXNat k) : S ⟶ S).app b'))
  obtain ⟨n, hn⟩ := nilXNat_isNilpotent (S.obj b')
  have hu : IsUnit (show End (S.obj b') from (nilXNat k).app (S.obj b')) :=
    (isUnit_iff_isIso _).2 this
  have h1 : (1 : End (S.obj b')) = 0 := (hu.pow n).mul_left_eq_zero.1 (by rw [hn, mul_zero])
  exact (IsZero.iff_id_eq_zero _).2 h1

theorem PolyRep.ρ_eq_of_xEnd_eq_zero {M : PolyRep k} (h : M.ρ (Multiplicative.ofAdd 1) = 0)
    (g : Multiplicative ℕ) : M.ρ g = if Multiplicative.toAdd g = 0 then 1 else 0 := by
  have hg : g = Multiplicative.ofAdd 1 ^ Multiplicative.toAdd g := by
    rw [← ofAdd_nsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
  rw [hg, map_pow, h, toAdd_pow, toAdd_ofAdd, smul_eq_mul, mul_one]
  split_ifs with h0
  · rw [h0, pow_zero]
  · exact zero_pow h0

variable (k) in
def nilLine : NilMod k :=
  ⟨⟨FGModuleCat.of k k, powersHom _ 0⟩, ⟨1, by
    rw [pow_one]
    refine Action.Hom.ext ?_
    change (powersHom (End (FGModuleCat.of k k)) 0) (Multiplicative.ofAdd 1) = 0
    rw [powersHom_apply, toAdd_ofAdd, pow_one]⟩⟩

variable (k) in
def nilLineOne : (nilU k).obj (nilLine k) := show k from 1

def nilLineTo {N : NilMod k} (hN : (nilXNat k).app N = 0) (v : (nilU k).obj N) :
    nilLine k ⟶ N :=
  ObjectProperty.homMk
    { hom := ObjectProperty.homMk (show ModuleCat.of k k ⟶ N.obj.V.obj from
        ModuleCat.ofHom (LinearMap.toSpanSingleton k _ v))
      comm g := by
        have h1 : (nilLine k).obj.ρ (Multiplicative.ofAdd 1) = 0 := by
          change (powersHom (End (FGModuleCat.of k k)) 0) (Multiplicative.ofAdd 1) = 0
          rw [powersHom_apply, toAdd_ofAdd, pow_one]
        have h2 : N.obj.ρ (Multiplicative.ofAdd 1) = 0 :=
          congrArg (fun f => f.hom.hom) hN
        rw [PolyRep.ρ_eq_of_xEnd_eq_zero h1, PolyRep.ρ_eq_of_xEnd_eq_zero h2]
        split_ifs
        · rw [End.one_def, End.one_def, Category.id_comp, Category.comp_id]
        · rw [zero_comp, comp_zero] }

theorem nilLineTo_one {N : NilMod k} (hN : (nilXNat k).app N = 0) (v : (nilU k).obj N) :
    ((nilU k).map (nilLineTo hN v)).hom (nilLineOne k) = v := one_smul k v

theorem nilMod_isZero_of_epi {X Y : NilMod k} (f : X ⟶ Y) [Epi f] (hX : IsZero X) : IsZero Y :=
  (IsZero.iff_id_eq_zero _).2 ((cancel_epi f).1 (hX.eq_of_src _ _))

theorem nilPair_simple_line (S : NilPair k) [Simple S] (b : Bool)
    (v : (nilU k).obj (S.obj ⟨b⟩)) (hv : v ≠ 0) :
    (∀ w, ∃ t : k, t • v = w) ∧ IsZero (S.obj ⟨!b⟩) := by
  have hx := nilXNat_app_eq_zero S ⟨b⟩
  cases b
  · let φ : (nilInF k).obj (nilLine k) ⟶ S := nilInFDesc (nilLineTo hx v)
    have hφ : φ ≠ 0 := fun h => hv <| by
      rw [← nilLineTo_one hx v]
      exact congrArg (fun g => ((nilU k).map (g.app ⟨false⟩)).hom (nilLineOne k)) h
    have := epi_of_nonzero_to_simple hφ
    have := (NatTrans.epi_iff_epi_app' (η := φ)).1 this
    refine ⟨fun w => ?_, nilMod_isZero_of_epi (φ.app ⟨true⟩) nilMod_isZero_zero⟩
    obtain ⟨t, rfl⟩ := nilU_surjective (φ.app ⟨false⟩) w
    exact ⟨t, rfl⟩
  · let φ : (nilInT k).obj (nilLine k) ⟶ S := nilInTDesc (nilLineTo hx v)
    have hφ : φ ≠ 0 := fun h => hv <| by
      rw [← nilLineTo_one hx v]
      exact congrArg (fun g => ((nilU k).map (g.app ⟨true⟩)).hom (nilLineOne k)) h
    have := epi_of_nonzero_to_simple hφ
    have := (NatTrans.epi_iff_epi_app' (η := φ)).1 this
    refine ⟨fun w => ?_, nilMod_isZero_of_epi (φ.app ⟨false⟩) nilMod_isZero_zero⟩
    obtain ⟨t, rfl⟩ := nilU_surjective (φ.app ⟨true⟩) w
    exact ⟨t, rfl⟩

theorem nilPair_endo_simple (S : NilPair k) [Simple S] (f : S ⟶ S) : ∃! c : k, f = c • 𝟙 S := by
  obtain ⟨b, hb⟩ : ∃ b : Bool, ¬ IsZero (S.obj ⟨b⟩) := by
    by_contra h
    push Not at h
    exact Simple.not_isZero S (Functor.isZero _ fun ⟨b⟩ => h b)
  obtain ⟨v, hv⟩ : ∃ v : (nilU k).obj (S.obj ⟨b⟩), v ≠ 0 := by
    by_contra h
    push Not at h
    refine hb ((IsZero.iff_id_eq_zero _).2 ((nilU k).map_injective ?_))
    ext w
    exact (h _).trans (h _).symm
  obtain ⟨hspan, hzero⟩ := nilPair_simple_line S b v hv
  obtain ⟨c, hc⟩ := hspan (((nilU k).map (f.app ⟨b⟩)).hom v)
  have key : f = c • 𝟙 S := by
    refine NatTrans.ext (funext fun ⟨b'⟩ => ?_)
    by_cases hb' : b' = b
    · subst hb'
      refine (nilU k).map_injective ?_
      ext w
      obtain ⟨t, rfl⟩ := hspan w
      rw [map_smul, ← hc]
      change t • c • v = c • t • v
      rw [smul_comm]
    · obtain rfl : b' = !b := by cases b <;> cases b' <;> simp_all
      exact hzero.eq_of_src _ _
  refine ⟨c, key, fun d hd => ?_⟩
  have : (d - c) • 𝟙 S = 0 := by rw [sub_smul, ← hd, ← key, sub_self]
  exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right (id_nonzero S))

theorem nilPair_simple_cases (S : NilPair k) [Simple S] :
    IsZero (S.obj ⟨false⟩) ∨ IsZero (S.obj ⟨true⟩) := by
  let ι : (nilInT k).obj (S.obj ⟨true⟩) ⟶ S := nilInTDesc (𝟙 _)
  have : Mono ι := (NatTrans.mono_iff_mono_app' (η := ι)).2 fun ⟨b⟩ => by
    cases b
    exacts [⟨fun _ _ _ => nilMod_isZero_zero.eq_of_tgt _ _⟩, inferInstanceAs (Mono (𝟙 _))]
  by_cases h : ι = 0
  · right
    exact (IsZero.iff_id_eq_zero _).2 (congrArg (fun g => g.app ⟨true⟩) h)
  · left
    have := (Simple.mono_isIso_iff_nonzero ι).2 h
    have : IsIso (ι.app ⟨false⟩) := inferInstance
    exact nilMod_isZero_zero.of_iso (asIso (ι.app ⟨false⟩)).symm

def nilIsoInF {M : NilPair k} (h : IsZero (M.obj ⟨true⟩)) : M ≅ (nilInF k).obj (M.obj ⟨false⟩) :=
  Discrete.natIso fun
    | ⟨false⟩ => Iso.refl _
    | ⟨true⟩ => h.isoZero

def nilIsoInT {M : NilPair k} (h : IsZero (M.obj ⟨false⟩)) : M ≅ (nilInT k).obj (M.obj ⟨true⟩) :=
  Discrete.natIso fun
    | ⟨false⟩ => h.isoZero
    | ⟨true⟩ => Iso.refl _

variable (k) in
def nilX : nilE k ⟶ nilE k :=
  Functor.whiskerLeft (nilEvF k) (Functor.whiskerRight (nilXNat k) (nilInT k))

theorem nilX_isNilpotent (M : NilPair k) :
    IsNilpotent ((show End ((nilE k).obj M) from (nilX k).app M) -
      algebraMap k (End ((nilE k).obj M)) 0) := by
  rw [map_zero, sub_zero]
  obtain ⟨n, hn⟩ := nilXNat_isNilpotent (M.obj ⟨false⟩)
  refine ⟨n, ?_⟩
  change ((nilInT k).mapEnd _ ((nilXNat k).app (M.obj ⟨false⟩))) ^ n = 0
  rw [← map_pow, hn]
  exact nilPair_hom_ext (nilMod_isZero_zero.eq_of_src _ _) rfl

variable (k) in
def jordanTwo : (Fin 2 → k) →ₗ[k] (Fin 2 → k) where
  toFun v := ![v 1, 0]
  map_add' v w := by ext i; fin_cases i <;> simp
  map_smul' c v := by ext i; fin_cases i <;> simp

variable (k) in
def nilJordanRep : PolyRep k :=
  ⟨FGModuleCat.of k (Fin 2 → k), powersHom _ (FGModuleCat.ofHom (jordanTwo k))⟩

variable (k) in
def nilJordan : NilMod k :=
  ⟨nilJordanRep k, ⟨2, by
    refine (Action.forget _ _).map_injective ?_
    rw [Functor.map_zero]
    refine (((Action.forget _ _).mapEnd (nilJordanRep k)).map_pow (nilJordanRep k).xEnd 2).trans ?_
    change (powersHom (End (FGModuleCat.of k (Fin 2 → k))) (FGModuleCat.ofHom (jordanTwo k))
      (Multiplicative.ofAdd 1)) ^ 2 = 0
    rw [powersHom_apply, toAdd_ofAdd, pow_one]
    refine ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun v => funext fun i => ?_))
    fin_cases i <;> rfl⟩⟩

variable (k) in
def nilJordanVec : (nilU k).obj (nilJordan k) := show Fin 2 → k from Pi.single 1 1

end NilModel

section NilSlTwo

open QuiverHecke

section NilHecke

variable {k : Type*} [Field k] {V : Type*} [Category V] [Preadditive V] [Linear k V] {E : V ⥤ V}

def nilHeckeGen (X : E ⟶ E) (T : E ⋙ E ⟶ E ⋙ E) (n : ℕ) : Gen Unit n → End (powE E n)
  | .idem _ => 1
  | .dot a _ => heckeX X n a
  | .cross i _ => heckeT T n i

theorem isHeckeAction_nil_of_subsingleton (X : E ⟶ E) (T : E ⋙ E ⟶ E ⋙ E)
    (h : ∀ n, Subsingleton (End (powE E (n + 2)))) : IsHeckeAction (.nil : HeckeType k) X T := by
  intro n
  let f : FreeAlgebra k (Gen Unit n) →ₐ[k] End (powE E n) :=
    FreeAlgebra.lift k (nilHeckeGen X T n)
  have hf : ∀ ⦃x y⦄, (Rel (0 : Matrix Unit Unit (MvPolynomial (Fin 2) k)) x y ∨
      x ∈ ({FreeAlgebra.ι k (.idem fun _ => ()) - 1} : Set _) ∧ y = 0) → f x = f y := by
    intro x y hxy
    rcases Nat.lt_or_ge n 2 with hn | hn
    · have : IsEmpty (Fin (n - 1)) := by rw [show n - 1 = 0 by omega]; exact Fin.isEmpty'
      rcases hxy with hxy | ⟨rfl, rfl⟩
      · cases hxy with
        | idem ν ν' =>
          rw [if_pos (Subsingleton.elim ν ν')]
          simp [f, nilHeckeGen]
        | dot a ν => simp [f, nilHeckeGen]
        | cross i => exact isEmptyElim i
        | dot_comm a b ν =>
          obtain rfl : a = b := Fin.ext (by omega)
          rfl
        | quad i => exact isEmptyElim i
        | far i => exact isEmptyElim i
        | braid i => exact isEmptyElim i
        | mixed i => exact isEmptyElim i
      · simp [f, nilHeckeGen]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      exact Subsingleton.elim _ _
  refine ⟨RingQuot.liftAlgHom k ⟨f, hf⟩, fun a => ?_, fun i => ?_⟩
  · simp [NilAffineHecke.dot, Hull.gen, f, nilHeckeGen]
  · simp [NilAffineHecke.cross, Hull.gen, f, nilHeckeGen]

end NilHecke

variable {k : Type} [Field k]

open ZeroObject

theorem isFiniteLengthLinear_nilPair : IsFiniteLengthLinear k (NilPair k) :=
  ⟨fun M => ⟨nilPair_isArtinianObject M, nilPair_isNoetherianObject M⟩,
    fun S _ f => nilPair_endo_simple S f⟩

theorem nil_isZero_powE (n : ℕ) (M : NilPair k) : IsZero ((powE (nilE k) (n + 2)).obj M) :=
  nil_isZero_inT nilMod_isZero_zero

instance (n : ℕ) : Subsingleton (End (powE (nilE k) (n + 2))) :=
  ⟨fun _ _ => NatTrans.ext (funext fun M => (nil_isZero_powE n M).eq_of_src _ _)⟩

theorem isHeckeAction_nilPair : IsHeckeAction (.nil : HeckeType k) (nilX k) 0 :=
  isHeckeAction_nil_of_subsingleton _ _ fun _ => inferInstance

variable (k) in
def nilData : CategorificationData k (NilPair k) where
  E := nilE k
  F := nilF k
  adj := nilAdj k
  X := nilX k
  T := 0
  leftAdjoint := ⟨nilAdj' k⟩

theorem nilX_not_scalar : ¬ ∃ a : k, ∀ M : NilPair k, (nilX k).app M = a • 𝟙 _ := by
  rintro ⟨a, ha⟩
  have h := congrArg (fun g : (nilE k).obj ((nilInF k).obj (nilJordan k)) ⟶
    (nilE k).obj ((nilInF k).obj (nilJordan k)) => ((nilU k).map (g.app ⟨true⟩)).hom
      (nilJordanVec k) 0) (ha ((nilInF k).obj (nilJordan k)))
  change jordanTwo k (Pi.single 1 1) 0 = a • (Pi.single 1 1 : Fin 2 → k) 0 at h
  simp [jordanTwo] at h

end NilSlTwo

def stdE : AddMonoid.End (ℤ × ℤ) := AddMonoidHom.mk' (fun v => (v.2, 0)) fun v w => by simp

def stdF : AddMonoid.End (ℤ × ℤ) := AddMonoidHom.mk' (fun v => (0, v.1)) fun v w => by simp

private theorem end_mul_apply (x y : AddMonoid.End (ℤ × ℤ)) (v : ℤ × ℤ) : (x * y) v = x (y v) :=
  rfl

private theorem end_sub_apply (x y : AddMonoid.End (ℤ × ℤ)) (v : ℤ × ℤ) :
    (x - y) v = x v - y v := rfl

private theorem end_neg_apply (x : AddMonoid.End (ℤ × ℤ)) (v : ℤ × ℤ) : (-x) v = -x v := rfl

private theorem end_nsmul_apply (x : AddMonoid.End (ℤ × ℤ)) (v : ℤ × ℤ) :
    (2 • x) v = x v + x v := by
  rw [two_nsmul]; rfl

private theorem end_zsmul_apply (x : AddMonoid.End (ℤ × ℤ)) (v : ℤ × ℤ) :
    ((2 : ℤ) • x) v = x v + x v := by
  rw [two_zsmul]; rfl

private theorem stdE_apply (v : ℤ × ℤ) : stdE v = (v.2, 0) := rfl

private theorem stdF_apply (v : ℤ × ℤ) : stdF v = (0, v.1) := rfl

private theorem fg_top : (⊤ : AddSubgroup (ℤ × ℤ)).FG :=
  (Module.Finite.iff_addGroup_fg.mp inferInstance : AddGroup.FG (ℤ × ℤ)).out

theorem isLocallyFiniteSlTwo_std : IsLocallyFiniteSlTwo stdE stdF := by
  refine ⟨?_, ?_, fun v => ⟨⊤, fg_top, trivial, fun _ _ => ⟨trivial, trivial⟩⟩⟩ <;>
  refine DFunLike.ext _ _ fun v => Prod.ext ?_ ?_ <;>
    simp only [end_sub_apply, end_mul_apply, end_neg_apply, end_nsmul_apply, stdE_apply,
      stdF_apply, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.fst_neg,
      Prod.snd_neg] <;> ring

theorem isIntegrable_std {ι : Type*} [Subsingleton ι] :
    IsIntegrableKacMoodyAction (fun _ _ : ι => (2 : ℤ)) (fun _ => stdE) (fun _ => stdF) := by
  refine ⟨fun _ _ => rfl, fun _ _ => ?_, fun _ _ => ?_,
    fun i j h => absurd (Subsingleton.elim i j) h, fun i j h => absurd (Subsingleton.elim i j) h,
    fun _ v => ⟨2, ?_, ?_⟩⟩
  · refine DFunLike.ext _ _ fun v => Prod.ext ?_ ?_ <;>
      simp only [end_sub_apply, end_mul_apply, end_zsmul_apply, stdE_apply, stdF_apply,
        Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] <;> ring
  · refine DFunLike.ext _ _ fun v => Prod.ext ?_ ?_ <;>
      simp only [end_sub_apply, end_mul_apply, end_neg_apply, end_zsmul_apply, stdE_apply,
        stdF_apply, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.fst_neg,
        Prod.snd_neg] <;> ring
  · simp [pow_two, end_mul_apply, stdE_apply]
  · simp [pow_two, end_mul_apply, stdF_apply]

theorem not_isIntegrable_one :
    ¬ IsIntegrableKacMoodyAction (fun _ _ : Unit => (2 : ℤ))
      (fun _ => (1 : AddMonoid.End (ℤ × ℤ))) (fun _ => 1) := by
  rintro ⟨-, h, -⟩
  have := congrArg (fun φ : AddMonoid.End (ℤ × ℤ) => φ (1, 0)) (h () ())
  simp [Prod.ext_iff] at this

def e12 : AddMonoid.End (ℤ × ℤ × ℤ) := AddMonoidHom.mk' (fun v => (v.2.1, 0, 0)) fun v w => by simp

def e23 : AddMonoid.End (ℤ × ℤ × ℤ) := AddMonoidHom.mk' (fun v => (0, v.2.2, 0)) fun v w => by simp

def e21 : AddMonoid.End (ℤ × ℤ × ℤ) := AddMonoidHom.mk' (fun v => (0, v.1, 0)) fun v w => by simp

def e32 : AddMonoid.End (ℤ × ℤ × ℤ) := AddMonoidHom.mk' (fun v => (0, 0, v.2.1)) fun v w => by simp

def slThreeE (i : ({0, 1} : Set ℚ)) : AddMonoid.End (ℤ × ℤ × ℤ) :=
  if (i : ℚ) = 0 then e12 else e23

def slThreeF (i : ({0, 1} : Set ℚ)) : AddMonoid.End (ℤ × ℤ × ℤ) :=
  if (i : ℚ) = 0 then e21 else e32

theorem isIntegrable_slThree :
    IsIntegrableKacMoodyAction (shiftCartan (1 : ℚˣ) {0, 1}) slThreeE slThreeF := by
  have key : ∀ P : ({0, 1} : Set ℚ) → Prop, P ⟨0, by simp⟩ → P ⟨1, by simp⟩ → ∀ i, P i := by
    rintro P h0 h1 ⟨i, hi⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    rcases hi with rfl | rfl
    exacts [h0, h1]
  have hE0 : slThreeE ⟨0, by simp⟩ = e12 := if_pos rfl
  have hE1 : slThreeE ⟨1, by simp⟩ = e23 := if_neg one_ne_zero
  have hF0 : slThreeF ⟨0, by simp⟩ = e21 := if_pos rfl
  have hF1 : slThreeF ⟨1, by simp⟩ = e32 := if_neg one_ne_zero
  have hC : ∀ i j, shiftCartan (1 : ℚˣ) {0, 1} i j = if i = j then 2 else -1 := by
    refine key _ (key _ ?_ ?_) (key _ ?_ ?_) <;> norm_num [shiftCartan]
  have ext3 : ∀ φ ψ : AddMonoid.End (ℤ × ℤ × ℤ), (∀ v, φ v = ψ v) → φ = ψ :=
    fun φ ψ h => DFunLike.ext _ _ h
  have hm : ∀ (φ ψ : AddMonoid.End (ℤ × ℤ × ℤ)) v, (φ * ψ) v = φ (ψ v) := fun _ _ _ => rfl
  have hs : ∀ (φ ψ : AddMonoid.End (ℤ × ℤ × ℤ)) v, (φ - ψ) v = φ v - ψ v := fun _ _ _ => rfl
  have hn : ∀ (φ : AddMonoid.End (ℤ × ℤ × ℤ)) v, (-φ) v = -φ v := fun _ _ => rfl
  have hz : ∀ (n : ℤ) (φ : AddMonoid.End (ℤ × ℤ × ℤ)) v, (n • φ) v = n • φ v :=
    fun _ _ _ => rfl
  have a12 : ∀ v, e12 v = (v.2.1, 0, 0) := fun _ => rfl
  have a23 : ∀ v, e23 v = (0, v.2.2, 0) := fun _ => rfl
  have a21 : ∀ v, e21 v = (0, v.1, 0) := fun _ => rfl
  have a32 : ∀ v, e32 v = (0, 0, v.2.1) := fun _ => rfl
  have sq0 : ∀ φ : AddMonoid.End (ℤ × ℤ × ℤ), (∀ v, φ (φ v) = 0) → ∀ v, (φ ^ 2) v = 0 :=
    fun φ h v => by rw [pow_two]; exact h v
  simp only [IsIntegrableKacMoodyAction, hC]
  refine ⟨key _ (key _ ?_ ?_) (key _ ?_ ?_), key _ (key _ ?_ ?_) (key _ ?_ ?_),
    key _ (key _ ?_ ?_) (key _ ?_ ?_), key _ (key _ ?_ ?_) (key _ ?_ ?_),
    key _ (key _ ?_ ?_) (key _ ?_ ?_), key _ ?_ ?_⟩
  all_goals simp only [hE0, hE1, hF0, hF1, ne_eq, not_true_eq_false, IsEmpty.forall_iff,
    Subtype.mk.injEq, one_ne_zero, zero_ne_one, not_false_eq_true, forall_const, if_true,
    if_false]
  all_goals first
    | (intro v; exact ⟨2, sq0 _ (fun _ => rfl) v,
        sq0 _ (fun _ => rfl) v⟩)
    | (constructor <;> refine ext3 _ _ fun v => ?_ <;>
        simp [hm, hs, a12, a23, a21, a32, Function.iterate_succ])
    | (refine ext3 _ _ fun v => ?_ <;> simp [hm, hs, hn, hz, a12, a23, a21, a32, Prod.ext_iff] <;>
        omega)

def slThreeFSwap (i : ({0, 1} : Set ℚ)) : AddMonoid.End (ℤ × ℤ × ℤ) :=
  if (i : ℚ) = 0 then e32 else e21

theorem not_isIntegrable_slThree_swap :
    ¬ IsIntegrableKacMoodyAction (shiftCartan (1 : ℚˣ) {0, 1}) slThreeE slThreeFSwap := by
  rintro ⟨-, -, -, h, -⟩
  have h' := congrArg (fun φ : AddMonoid.End (ℤ × ℤ × ℤ) => φ (0, 1, 0))
    (h ⟨0, by simp⟩ ⟨1, by simp⟩ (by simp))
  rw [show slThreeE ⟨0, by simp⟩ = e12 from if_pos rfl,
    show slThreeFSwap ⟨1, by simp⟩ = e21 from if_neg one_ne_zero] at h'
  have : ((0, 0, 0) : ℤ × ℤ × ℤ) = (0, 1, 0) := h'
  simp at this

theorem isIntegrableKacMoodyAction_iff_toLieAlgebra {I K : Type*} [DecidableEq I]
    [AddCommGroup K] (C : Matrix I I ℤ) (hC : ∀ i j, i ≠ j → C i j ≤ 0)
    (e f : I → AddMonoid.End K) :
    IsIntegrableKacMoodyAction C e f ↔
      (∃ ρ : Matrix.ToLieAlgebra ℤ C →ₗ⁅ℤ⁆ AddMonoid.End K,
        (∀ i, ρ ((LieSubmodule.Quotient.mk
          (FreeLieAlgebra.of ℤ (CartanMatrix.Generators.E i)))) = e i) ∧
        ∀ i, ρ ((LieSubmodule.Quotient.mk
          (FreeLieAlgebra.of ℤ (CartanMatrix.Generators.F i)))) = f i) ∧
      ∀ i v, ∃ n : ℕ, (e i ^ n) v = 0 ∧ (f i ^ n) v = 0 := by
  have htoNat : ∀ i j, i ≠ j → (1 - C i j).toNat = (-C i j).toNat + 1 := fun i j hij => by
    have := hC i j hij; omega
  constructor
  · rintro ⟨hHH, hHE, hHF, hEF, hSerre, hnil⟩
    let φ : CartanMatrix.Generators I → AddMonoid.End K := fun
      | .H i => e i * f i - f i * e i
      | .E i => e i
      | .F i => f i
    let ψ := FreeLieAlgebra.lift ℤ φ
    have hof : ∀ g, ψ (FreeLieAlgebra.of ℤ g) = φ g := fun g => FreeLieAlgebra.lift_of_apply φ g
    have hker : CartanMatrix.Relations.toSet ℤ C ⊆ ψ.ker := by
      rintro x ((((( ⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩) | ⟨⟨i, j⟩, rfl⟩) | ⟨⟨i, j⟩, rfl⟩) |
        ⟨⟨i, j⟩, rfl⟩) | ⟨⟨i, j⟩, rfl⟩) <;> rw [SetLike.mem_coe, LieHom.mem_ker]
      · simp only [CartanMatrix.Relations.HH, Function.uncurry_apply_pair, Function.comp_apply,
          LieHom.map_lie, hof, addEnd_lie, φ]
        rw [hHH i j, sub_self]
      · simp only [CartanMatrix.Relations.EF, Function.uncurry_apply_pair, Function.comp_apply]
        split_ifs with hij
        · subst hij
          simp only [map_sub, LieHom.map_lie, hof, addEnd_lie, φ, sub_self]
        · simp only [LieHom.map_lie, hof, addEnd_lie, φ]
          rw [hEF i j hij, sub_self]
      · simp only [CartanMatrix.Relations.HE, Function.uncurry_apply_pair, Function.comp_apply,
          map_sub, LieHom.map_lie, map_zsmul, hof, addEnd_lie, φ]
        rw [hHE i j, sub_self]
      · simp only [CartanMatrix.Relations.HF, Function.uncurry_apply_pair, Function.comp_apply,
          map_add, LieHom.map_lie, map_zsmul, hof, addEnd_lie, φ]
        rw [hHF i j, neg_add_cancel]
      · simp only [CartanMatrix.Relations.adE, Function.uncurry_apply_pair, Function.comp_apply]
        refine (map_ad_pow ψ _ _ _).trans ?_
        rw [ψ.map_lie, hof, hof, addEnd_lie]
        by_cases hij : i = j
        · subst hij
          simp only [φ, sub_self]
          exact Function.iterate_fixed (by simp) _
        · have := (hSerre i j hij).1
          rw [htoNat i j hij, Function.iterate_succ_apply] at this
          exact this
      · simp only [CartanMatrix.Relations.adF, Function.uncurry_apply_pair, Function.comp_apply]
        refine (map_ad_pow ψ _ _ _).trans ?_
        rw [ψ.map_lie, hof, hof, addEnd_lie]
        by_cases hij : i = j
        · subst hij
          simp only [φ, sub_self]
          exact Function.iterate_fixed (by simp) _
        · have := (hSerre i j hij).2
          rw [htoNat i j hij, Function.iterate_succ_apply] at this
          exact this
    exact ⟨⟨liftToLie C ψ hker, fun i => hof _, fun i => hof _⟩, hnil⟩
  · rintro ⟨⟨ρ, hE, hF⟩, hnil⟩
    let π : @LieHom ℤ (FreeLieAlgebra ℤ (CartanMatrix.Generators I)) (Matrix.ToLieAlgebra ℤ C)
        _ _ (FreeLieAlgebra.instLieAlgebra ℤ _) _ _ :=
      { (CartanMatrix.Relations.toIdeal ℤ C).toSubmodule.mkQ with
        map_lie' := fun {x y} => LieSubmodule.Quotient.mk_bracket _ x y }
    let ψ := ρ.comp π
    have hrel : ∀ x ∈ CartanMatrix.Relations.toSet ℤ C, ψ x = 0 := fun x hx => by
      show ρ (LieSubmodule.Quotient.mk x) = 0
      rw [(LieSubmodule.Quotient.mk_eq_zero' (N := CartanMatrix.Relations.toIdeal ℤ C)).2
        (LieSubmodule.subset_lieSpan hx)]
      exact ρ.map_zero
    have hψE : ∀ i, ψ (FreeLieAlgebra.of ℤ (.E i)) = e i := hE
    have hψF : ∀ i, ψ (FreeLieAlgebra.of ℤ (.F i)) = f i := hF
    have hψH : ∀ i, ψ (FreeLieAlgebra.of ℤ (.H i)) = e i * f i - f i * e i := fun i => by
      have := hrel _ (Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr ⟨(i, i), rfl⟩)
      simp only [CartanMatrix.Relations.EF, Function.uncurry_apply_pair, Function.comp_apply,
        if_true, map_sub, LieHom.map_lie, hψE, hψF, addEnd_lie, sub_eq_zero] at this
      exact this.symm
    refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_, fun i j hij => ?_, fun i j hij => ?_,
      hnil⟩
    · have := hrel _ (Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl ⟨(i, j), rfl⟩)
      simp only [CartanMatrix.Relations.HH, Function.uncurry_apply_pair, Function.comp_apply,
        LieHom.map_lie, hψH, addEnd_lie, sub_eq_zero] at this
      exact this
    · have := hrel _ (Or.inl <| Or.inl <| Or.inl <| Or.inr ⟨(i, j), rfl⟩)
      simp only [CartanMatrix.Relations.HE, Function.uncurry_apply_pair, Function.comp_apply,
        map_sub, LieHom.map_lie, map_zsmul, hψH, hψE, addEnd_lie,
        sub_eq_zero] at this
      exact this
    · have := hrel _ (Or.inl <| Or.inl <| Or.inr ⟨(i, j), rfl⟩)
      simp only [CartanMatrix.Relations.HF, Function.uncurry_apply_pair, Function.comp_apply,
        map_add, LieHom.map_lie, map_zsmul, hψH, hψF, addEnd_lie,
        add_eq_zero_iff_eq_neg] at this
      exact this
    · have := hrel _ (Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr ⟨(i, j), rfl⟩)
      simp only [CartanMatrix.Relations.EF, Function.uncurry_apply_pair, Function.comp_apply,
        if_neg hij, LieHom.map_lie, hψE, hψF, addEnd_lie, sub_eq_zero] at this
      exact this
    · have hE' := hrel _ (Or.inl <| Or.inr ⟨(i, j), rfl⟩)
      have hF' := hrel _ (Or.inr ⟨(i, j), rfl⟩)
      simp only [CartanMatrix.Relations.adE, CartanMatrix.Relations.adF,
        Function.uncurry_apply_pair, Function.comp_apply] at hE' hF'
      replace hE' := (map_ad_pow ψ _ _ _).symm.trans hE'
      replace hF' := (map_ad_pow ψ _ _ _).symm.trans hF'
      erw [ψ.map_lie, hψE, hψE, addEnd_lie] at hE'
      erw [ψ.map_lie, hψF, hψF, addEnd_lie] at hF'
      rw [htoNat i j hij, Function.iterate_succ_apply, Function.iterate_succ_apply]
      exact ⟨hE', hF'⟩

theorem shiftCartan_single : shiftCartan (1 : ℚˣ) {0} ⟨0, by simp⟩ ⟨0, by simp⟩ = 2 := by
  simp [shiftCartan]

theorem shiftCartan_chain : shiftCartan (1 : ℚˣ) {0, 1} ⟨0, by simp⟩ ⟨1, by simp⟩ = -1 := by
  norm_num [shiftCartan]

theorem shiftCartan_neg_one :
    shiftCartan (-1 : ℚˣ) {1, -1} ⟨1, by simp⟩ ⟨-1, by simp⟩ = -2 := by
  norm_num [shiftCartan]

theorem isIntegrable_shiftCartan_single :
    IsIntegrableKacMoodyAction (shiftCartan (1 : ℚˣ) {0}) (fun _ => stdE) (fun _ => stdF) := by
  have h : shiftCartan (1 : ℚˣ) {0} = fun _ _ => 2 := by
    funext i j
    simp [shiftCartan, Subsingleton.elim i j]
  rw [h]
  exact isIntegrable_std

def WeightData.free {I : Type*} (C : Matrix I I ℤ) : WeightData C (I →₀ ℤ) where
  simpleRoot i := Finsupp.single i 1
  simpleCoroot i := (Finsupp.linearCombination ℤ (C i)).toAddMonoidHom
  pairing_simpleCoroot_simpleRoot i j := by simp [Finsupp.linearCombination_single]

theorem weightData_univ_nonempty :
    Nonempty (WeightData (shiftCartan (1 : ℚˣ) (Set.univ : Set ℚ)) ((Set.univ : Set ℚ) →₀ ℤ)) :=
  ⟨WeightData.free _⟩

def weightDataSlTwo : WeightData (shiftCartan (1 : ℚˣ) ({0} : Set ℚ)) ℤ where
  simpleRoot _ := 2
  simpleCoroot _ := AddMonoidHom.id ℤ
  pairing_simpleCoroot_simpleRoot i j := by
    simp [shiftCartan, Subsingleton.elim i j]

section Decomposition

variable {k : Type*} [Field k] {V : Type*} [Category V] [Preadditive V] [Linear k V]
  {E : V ⥤ V} {X : E ⟶ E} {I : Set k} (d : EigenDecomposition E X I)

theorem res_app_sub_isNilpotent (i : I) (M : V) :
    IsNilpotent ((show End ((d.part i).obj M) from (d.res i).app M) -
      algebraMap k (End ((d.part i).obj M)) (i : k)) :=
  d.eigen i M

theorem x_one_add (i : I) : d.x 1 i + algebraMap k _ (i : k) = d.res i := by
  simp [EigenDecomposition.x]

theorem smul_x_of_ne_one (q : kˣ) (hq : (q : k) ≠ 1) (i : I) (hi : (i : k) ≠ 0) :
    (i : k) • (d.x q i + 1) = d.res i := by
  rw [EigenDecomposition.x, if_neg hq, sub_add_cancel, smul_smul, mul_inv_cancel₀ hi, one_smul]

/-- The dots are locally nilpotent. -/
theorem isNilpotent_x_app (q : kˣ) (i : I) (hi : (q : k) ≠ 1 → (i : k) ≠ 0) (M : V) :
    IsNilpotent (show End ((d.part i).obj M) from (d.x q i).app M) := by
  have h := d.eigen i M
  by_cases hq : (q : k) = 1
  · rw [EigenDecomposition.x, if_pos hq]
    exact h
  · have e : (show End ((d.part i).obj M) from (d.x q i).app M) =
        (i : k)⁻¹ • ((show End ((d.part i).obj M) from (d.incl i ≫ X ≫ d.proj i).app M) -
          algebraMap k (End ((d.part i).obj M)) (i : k)) := by
      rw [EigenDecomposition.x, if_neg hq, smul_sub, Algebra.algebraMap_eq_smul_one, smul_smul,
        inv_mul_cancel₀ (hi hq), one_smul]
      rfl
    rw [e]
    exact h.smul _

theorem dx_app (a b : I) (c : k) (M : V) :
    (d.dx a b c).app M =
      c • (d.part a).map ((d.res b).app M) - (d.res a).app ((d.part b).obj M) := by
  rfl

/-- A part of a linear functor is linear. -/
theorem linear_part [E.Linear k] (i : I) : (d.part i).Linear k where
  map_smul {M N} f r := by
    have h : ∀ g : M ⟶ N, (d.part i).map g =
        (d.incl i).app M ≫ E.map g ≫ (d.proj i).app N := fun g => by
      rw [(d.proj i).naturality, ← Category.assoc, ← NatTrans.comp_app, d.incl_proj,
        NatTrans.id_app, Category.id_comp]
    rw [h, h, E.map_smul, Linear.smul_comp, Linear.comp_smul]

/-- `E_a X` has the eigenvalue `b` on `E_a E_b`. -/
theorem isNilpotent_map_res_sub [E.Linear k] (a b : I) (M : V) :
    IsNilpotent ((show End ((d.part a).obj ((d.part b).obj M)) from
      (d.part a).map ((d.res b).app M)) - algebraMap k _ (b : k)) := by
  have := linear_part d a
  obtain ⟨n, hn⟩ := d.eigen b M
  have e : (show End ((d.part a).obj ((d.part b).obj M)) from (d.part a).map ((d.res b).app M)) -
      algebraMap k _ (b : k) = Functor.mapEnd ((d.part b).obj M) (d.part a)
        ((show End ((d.part b).obj M) from (d.res b).app M) - algebraMap k _ (b : k)) := by
    change (d.part a).map ((d.res b).app M) - (b : k) • 𝟙 _ =
      (d.part a).map ((d.res b).app M - (b : k) • 𝟙 _)
    rw [Functor.map_sub, Functor.map_smul, CategoryTheory.Functor.map_id]
  refine ⟨n, ?_⟩
  rw [e, ← map_pow]
  exact (congrArg (d.part a).map hn).trans ((d.part a).map_zero _ _)

/-- `c · E_a X - X E_b` has the eigenvalue `c b - a` on `E_a E_b`. -/
theorem isNilpotent_dx_app_sub [E.Linear k] (a b : I) (c : k) (M : V) :
    IsNilpotent ((show End ((d.part a).obj ((d.part b).obj M)) from (d.dx a b c).app M) -
      algebraMap k _ (c * b - a)) := by
  let u : End ((d.part a).obj ((d.part b).obj M)) := (d.part a).map ((d.res b).app M)
  let v : End ((d.part a).obj ((d.part b).obj M)) := (d.res a).app _
  have hu : IsNilpotent (u - algebraMap k _ (b : k)) := isNilpotent_map_res_sub d a b M
  have hv : IsNilpotent (v - algebraMap k _ (a : k)) := d.eigen a ((d.part b).obj M)
  have huv : Commute u v := ((d.res a).naturality ((d.res b).app M)).symm
  have hc : Commute (u - algebraMap k _ (b : k)) (v - algebraMap k _ (a : k)) :=
    (huv.sub_right (Algebra.commutes _ _).symm).sub_left (Algebra.commutes _ _)
  have e : (show End ((d.part a).obj ((d.part b).obj M)) from (d.dx a b c).app M) -
      algebraMap k _ (c * b - a) =
        c • (u - algebraMap k _ (b : k)) - (v - algebraMap k _ (a : k)) := by
    change c • u - v - _ = _
    rw [map_sub, map_mul, ← Algebra.smul_def]
    module
  rw [e]
  exact (hc.smul_left c).isNilpotent_sub (hu.smul c) hv

/-- `c · E_a X - X E_b + e` is invertible on `E_a E_b` if its eigenvalue `c b - a + e` is not 0. -/
theorem isUnit_dx_add [E.Linear k] (a b : I) (c e : k) (h : c * b - a + e ≠ 0) :
    IsUnit (d.dx a b c + algebraMap k _ e) := by
  rw [isUnit_iff_isIso, NatTrans.isIso_iff_isIso_app]
  intro M
  let A := (d.part a).obj ((d.part b).obj M)
  have h1 : IsUnit (algebraMap k (End A) (c * b - a + e) +
      ((show End A from (d.dx a b c).app M) - algebraMap k (End A) (c * b - a))) :=
    IsNilpotent.isUnit_add_left_of_commute (isNilpotent_dx_app_sub d a b c M)
      ((isUnit_iff_ne_zero.2 h).map (algebraMap k (End A))) (Algebra.commutes _ _).symm
  have h2 : (show End A from NatTrans.app (d.dx a b c + algebraMap k _ e) M) =
      (show End A from (d.dx a b c).app M) + algebraMap k (End A) e := rfl
  rw [map_add, add_right_comm, add_sub_cancel, ← h2] at h1
  exact (isUnit_iff_isIso _).1 h1

theorem tRes_zero (i j : I) : d.tRes 0 i j = 0 := by
  simp [EigenDecomposition.tRes]

theorem tauSelf_one (T : E ⋙ E ⟶ E ⋙ E) (i : I) (h : IsUnit (d.dx i i 1 + 1)) :
    (d.dx i i 1 + 1) * d.tauSelf T 1 i =
      (show End (d.part i ⋙ d.part i) from d.tRes T i i) - 1 := by
  rw [EigenDecomposition.tauSelf, if_pos Units.val_one, ← mul_assoc,
    Ring.mul_inverse_cancel _ h, one_mul]

theorem tauSelf_of_ne_one (T : E ⋙ E ⟶ E ⋙ E) (q : kˣ) (hq : (q : k) ≠ 1) (i : I)
    (h : IsUnit (d.dx i i q)) :
    d.dx i i q * d.tauSelf T q i =
      (i : k) • ((show End (d.part i ⋙ d.part i) from d.tRes T i i) -
        algebraMap k _ (q : k)) := by
  rw [EigenDecomposition.tauSelf, if_neg hq, mul_smul_comm, ← mul_assoc,
    Ring.mul_inverse_cancel _ h, one_mul]

theorem tau_self (T : E ⋙ E ⟶ E ⋙ E) (q : kˣ) (i : I) : d.tau T q i i = d.tauSelf T q i := by
  rw [EigenDecomposition.tau, dif_pos rfl]

theorem tau_of_eq_add_one (T : E ⋙ E ⟶ E ⋙ E) (i j : I) (hij : i ≠ j) (h : (j : k) = i + 1) :
    d.tau T 1 i j = d.tRes T i j ≫ d.dx j i 1 := by
  rw [EigenDecomposition.tau, dif_neg hij, if_pos Units.val_one, if_pos h]

theorem EigenDecomposition.isZero_part_of_not_mem {G : V ⥤ V} {Y : G ⟶ G}
    (d : EigenDecomposition G Y I) (M : V) (s : Finset I)
    (hs : ∑ i ∈ s, (d.proj i ≫ d.incl i).app M = 𝟙 _) (j : I) (hj : j ∉ s) :
    IsZero ((d.part j).obj M) := by
  rw [IsZero.iff_id_eq_zero]
  have h := congrArg (fun φ => (d.incl j).app M ≫ φ ≫ (d.proj j).app M) hs
  simp only [Category.id_comp, ← NatTrans.comp_app, d.incl_proj, NatTrans.id_app,
    Preadditive.sum_comp, Preadditive.comp_sum] at h
  rw [← h]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hne : j ≠ i := fun hji => hj (hji ▸ hi)
  simp only [NatTrans.comp_app, Category.assoc]
  rw [← Category.assoc, ← NatTrans.comp_app, d.incl_proj_of_ne j i hne, NatTrans.app_zero,
    zero_comp]

end Decomposition

section Crossing

variable {k : Type*} [Field k] {V : Type*} [Category V] [Preadditive V] [Linear k V]

/-- A map that intertwines endomorphisms with distinct eigenvalues is zero. -/
theorem eq_zero_of_comp_eq {A B : V} {u : End A} {v : End B} {a b : k} (hab : a ≠ b)
    (hu : IsNilpotent (u - algebraMap k (End A) a)) (hv : IsNilpotent (v - algebraMap k (End B) b))
    {f : A ⟶ B} (h : End.asHom u ≫ f = f ≫ End.asHom v) : f = 0 := by
  obtain ⟨n, hn⟩ := hv
  have key : ∀ m, End.asHom ((u - algebraMap k (End A) b) ^ m) ≫ f =
      f ≫ End.asHom ((v - algebraMap k (End B) b) ^ m) := fun m => by
    induction m with
    | zero => exact (Category.id_comp f).trans (Category.comp_id f).symm
    | succ m ih =>
      have h1 : End.asHom (u - algebraMap k (End A) b) ≫ f =
          f ≫ End.asHom (v - algebraMap k (End B) b) := by
        change (End.asHom u - b • 𝟙 A) ≫ f = f ≫ (End.asHom v - b • 𝟙 B)
        rw [Preadditive.sub_comp, Preadditive.comp_sub, h, Linear.smul_comp, Linear.comp_smul,
          Category.id_comp, Category.comp_id]
      rw [pow_succ, pow_succ]
      change (End.asHom _ ≫ End.asHom _) ≫ f = f ≫ End.asHom _ ≫ End.asHom _
      rw [Category.assoc, ih, ← Category.assoc, h1, Category.assoc]
  have hU : IsUnit (u - algebraMap k (End A) b) := by
    have := IsNilpotent.isUnit_add_left_of_commute hu
      ((isUnit_iff_ne_zero.2 (sub_ne_zero.2 hab)).map (algebraMap k (End A)))
      (Algebra.commutes _ _).symm
    rwa [map_sub, sub_add_sub_cancel'] at this
  have : IsIso (End.asHom ((u - algebraMap k (End A) b) ^ n)) := (isUnit_iff_isIso _).1 (hU.pow n)
  have h0 := key n
  rw [hn] at h0
  rw [← cancel_epi (End.asHom ((u - algebraMap k (End A) b) ^ n)), h0]
  exact comp_zero.trans comp_zero.symm

variable {E : V ⥤ V} {X : E ⟶ E} {I : Set k} (d : EigenDecomposition E X I)

/-- The projections to the parts in a large finite set add up to the identity. -/
theorem exists_sum_eq (M : V) (t : Finset I) :
    ∃ s, t ⊆ s ∧ ∑ i ∈ s, (d.proj i ≫ d.incl i).app M = 𝟙 _ := by
  classical
  obtain ⟨s, hs⟩ := d.sum_eq M
  refine ⟨s ∪ t, Finset.subset_union_right, ?_⟩
  rw [← hs]
  refine (Finset.sum_subset Finset.subset_union_left fun i _ hi => ?_).symm
  have h := EigenDecomposition.isZero_part_of_not_mem d M s hs i hi
  rw [NatTrans.comp_app, h.eq_of_src ((d.incl i).app M) 0, comp_zero]

theorem incl_comp (i : I) : d.incl i ≫ X = End.asHom (d.res i) ≫ d.incl i := by
  ext M
  obtain ⟨s, hi, hs⟩ := exists_sum_eq d M {i}
  rw [← Category.comp_id ((d.incl i ≫ X).app M), ← hs, Preadditive.comp_sum,
    Finset.sum_eq_single_of_mem i (hi (Finset.mem_singleton_self i)) fun j _ hj => ?_]
  · simp [EigenDecomposition.res, End.asHom]
  · have := congrArg (fun f => NatTrans.app f M) (d.diag i j hj.symm)
    simp only [NatTrans.comp_app, NatTrans.app_zero] at this
    simp only [NatTrans.comp_app, Category.assoc]
    rw [reassoc_of% this, zero_comp]

theorem comp_proj (i : I) : X ≫ d.proj i = d.proj i ≫ End.asHom (d.res i) := by
  ext M
  obtain ⟨s, hi, hs⟩ := exists_sum_eq d M {i}
  rw [← Category.id_comp ((X ≫ d.proj i).app M), ← hs, Preadditive.sum_comp,
    Finset.sum_eq_single_of_mem i (hi (Finset.mem_singleton_self i)) fun j _ hj => ?_]
  · simp [EigenDecomposition.res, End.asHom]
  · have := congrArg (fun f => NatTrans.app f M) (d.diag j i hj)
    simp only [NatTrans.comp_app, NatTrans.app_zero] at this
    simp only [NatTrans.comp_app, Category.assoc]
    rw [this, comp_zero]

/-- `E_a X` on `E_a E_b`. -/
abbrev xIn (a b : I) : End (d.part b ⋙ d.part a) :=
  Functor.whiskerRight (End.asHom (d.res b)) (d.part a)

/-- `X E_b` on `E_a E_b`. -/
abbrev xOut (a b : I) : End (d.part b ⋙ d.part a) :=
  Functor.whiskerLeft (d.part b) (End.asHom (d.res a))

theorem dx_one (a b : I) : d.dx a b 1 = xIn d a b - xOut d a b := by
  rw [EigenDecomposition.dx, one_smul]

theorem commute_xIn_xOut (a b : I) : Commute (xIn d a b) (xOut d a b) :=
  NatTrans.ext (funext fun M =>
    ((End.asHom (d.res a)).naturality ((End.asHom (d.res b)).app M)).symm)

/-- The part `E_a E_b ⟶ E_c E_e` of `T`. -/
abbrev entry (T : E ⋙ E ⟶ E ⋙ E) (a b c e : I) : d.part b ⋙ d.part a ⟶ d.part e ⋙ d.part c :=
  (d.incl b ◫ d.incl a) ≫ T ≫ (d.proj e ◫ d.proj c)

theorem entry_id (a b : I) : entry d (𝟙 _) a b a b = 𝟙 _ := by
  rw [entry, Category.id_comp, ← NatTrans.exchange, d.incl_proj, d.incl_proj]
  exact NatTrans.ext (by ext; simp)

theorem entry_id_of_ne {a b c e : I} (h : a ≠ c ∨ b ≠ e) : entry d (𝟙 _) a b c e = 0 := by
  rw [entry, Category.id_comp, ← NatTrans.exchange]
  rcases h with h | h <;> rw [d.incl_proj_of_ne _ _ h] <;> ext <;> simp

theorem xIn_comp_entry (S : E ⋙ E ⟶ E ⋙ E) (a b c e : I) :
    End.asHom (xIn d a b) ≫ entry d S a b c e =
      entry d (Functor.whiskerRight X E ≫ S) a b c e := by
  have h : (d.incl b ◫ d.incl a) ≫ Functor.whiskerRight X E =
      End.asHom (xIn d a b) ≫ (d.incl b ◫ d.incl a) := by
    rw [End.asHom, xIn, ← Functor.hcomp_id, ← Functor.hcomp_id, ← NatTrans.exchange,
      ← NatTrans.exchange, incl_comp, Category.id_comp, Category.comp_id]
  simp only [entry, Category.assoc, reassoc_of% h]

theorem xOut_comp_entry (S : E ⋙ E ⟶ E ⋙ E) (a b c e : I) :
    End.asHom (xOut d a b) ≫ entry d S a b c e =
      entry d (Functor.whiskerLeft E X ≫ S) a b c e := by
  have h : (d.incl b ◫ d.incl a) ≫ Functor.whiskerLeft E X =
      End.asHom (xOut d a b) ≫ (d.incl b ◫ d.incl a) := by
    rw [End.asHom, xOut, ← Functor.id_hcomp, ← Functor.id_hcomp, ← NatTrans.exchange,
      ← NatTrans.exchange, incl_comp, Category.id_comp, Category.comp_id]
  simp only [entry, Category.assoc, reassoc_of% h]

theorem entry_comp_xIn (S : E ⋙ E ⟶ E ⋙ E) (a b c e : I) :
    entry d S a b c e ≫ End.asHom (xIn d c e) =
      entry d (S ≫ Functor.whiskerRight X E) a b c e := by
  have h : Functor.whiskerRight X E ≫ (d.proj e ◫ d.proj c) =
      (d.proj e ◫ d.proj c) ≫ End.asHom (xIn d c e) := by
    rw [End.asHom, xIn, ← Functor.hcomp_id, ← Functor.hcomp_id, ← NatTrans.exchange,
      ← NatTrans.exchange, comp_proj, Category.id_comp, Category.comp_id]
  simp only [entry, Category.assoc, h]

theorem entry_comp_xOut (S : E ⋙ E ⟶ E ⋙ E) (a b c e : I) :
    entry d S a b c e ≫ End.asHom (xOut d c e) =
      entry d (S ≫ Functor.whiskerLeft E X) a b c e := by
  have h : Functor.whiskerLeft E X ≫ (d.proj e ◫ d.proj c) =
      (d.proj e ◫ d.proj c) ≫ End.asHom (xOut d c e) := by
    rw [End.asHom, xOut, ← Functor.id_hcomp, ← Functor.id_hcomp, ← NatTrans.exchange,
      ← NatTrans.exchange, comp_proj, Category.id_comp, Category.comp_id]
  simp only [entry, Category.assoc, h]

theorem eq_zero_of_xOut_comp_eq [E.Linear k] {a b c e : I}
    {S : d.part b ⋙ d.part a ⟶ d.part e ⋙ d.part c} (h : a ≠ e)
    (hS : End.asHom (xOut d a b) ≫ S = S ≫ End.asHom (xIn d c e)) : S = 0 := by
  ext M
  exact eq_zero_of_comp_eq (Subtype.coe_ne_coe.2 h) (d.eigen a ((d.part b).obj M))
    (isNilpotent_map_res_sub d c e M) (congrArg (fun f => NatTrans.app f M) hS)

theorem eq_zero_of_xIn_comp_eq [E.Linear k] {a b c e : I}
    {S : d.part b ⋙ d.part a ⟶ d.part e ⋙ d.part c} (h : b ≠ c)
    (hS : End.asHom (xIn d a b) ≫ S = S ≫ End.asHom (xOut d c e)) : S = 0 := by
  ext M
  exact eq_zero_of_comp_eq (Subtype.coe_ne_coe.2 h) (isNilpotent_map_res_sub d a b M)
    (d.eigen c ((d.part e).obj M)) (congrArg (fun f => NatTrans.app f M) hS)

/-- The entries of a composite, when the middle factor is one of two parts. -/
theorem entry_comp [E.Additive] (S S' : E ⋙ E ⟶ E ⋙ E) {a b : I} (hab : a ≠ b)
    (h : ∀ c e, (c, e) ≠ (a, b) → (c, e) ≠ (b, a) → entry d S a b c e = 0) :
    entry d (S ≫ S') a b a b = entry d S a b a b ≫ entry d S' a b a b +
      entry d S a b b a ≫ entry d S' b a a b := by
  classical
  ext M
  obtain ⟨s, hs, hs'⟩ := exists_sum_eq d (E.obj M) {a, b}
  obtain ⟨t, ht, ht'⟩ := exists_sum_eq d M {a, b}
  have key : ∑ x ∈ s ×ˢ t, (d.proj x.2 ◫ d.proj x.1).app M ≫ (d.incl x.2 ◫ d.incl x.1).app M =
      𝟙 _ := by
    have h1 : ∀ x : I × I, (d.proj x.2 ◫ d.proj x.1).app M ≫ (d.incl x.2 ◫ d.incl x.1).app M =
        (d.proj x.1 ≫ d.incl x.1).app (E.obj M) ≫ E.map ((d.proj x.2 ≫ d.incl x.2).app M) :=
      fun x => by rw [← NatTrans.comp_app, ← NatTrans.exchange, NatTrans.hcomp_app]
    simp only [h1, Finset.sum_product, ← Preadditive.comp_sum, ← Functor.map_sum, ht',
      ← Preadditive.sum_comp, hs']
    simp
  have h2 : (entry d (S ≫ S') a b a b).app M = ∑ x ∈ s ×ˢ t, (entry d S a b x.1 x.2).app M ≫
      (entry d S' x.1 x.2 a b).app M := by
    have := congrArg (fun f => (d.incl b ◫ d.incl a).app M ≫ S.app M ≫ f ≫ S'.app M ≫
      (d.proj b ◫ d.proj a).app M) key
    simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.id_comp] at this
    simp only [entry, NatTrans.comp_app, Category.assoc]
    simpa only [Category.assoc] using this.symm
  rw [h2, Finset.sum_eq_add_of_mem (a, b) (b, a)]
  · rfl
  · exact Finset.mem_product.2 ⟨hs (by simp), ht (by simp)⟩
  · exact Finset.mem_product.2 ⟨hs (by simp), ht (by simp)⟩
  · simpa using fun h => absurd h hab
  · rintro ⟨c, e⟩ _ ⟨h3, h4⟩
    rw [h c e h3 h4, NatTrans.app_zero, zero_comp]

theorem mul_sub_add_mul {R : Type*} [Ring R] {t x y z : R} (h : t * y - x * t = z)
    (hxy : Commute x y) (hxz : Commute x z) :
    (t * (x - y) + z) * y = x * (t * (x - y) + z) := by
  have h' : t * y = x * t + z := by rw [← h, add_sub_cancel]
  rw [add_mul, mul_assoc, (hxy.sub_left (Commute.refl y)).eq, ← mul_assoc, h', add_mul, mul_add,
    hxz.eq, mul_assoc, add_assoc, ← mul_add, sub_add_cancel]

theorem sub_mul_add_mul {R : Type*} [Ring R] {t x y z : R} (h : t * y - x * t = z)
    (hxy : Commute x y) (hyz : Commute y z) :
    ((x - y) * t + z) * y = x * ((x - y) * t + z) := by
  have h' : t * y = x * t + z := by rw [← h, add_sub_cancel]
  rw [add_mul, mul_assoc, h', mul_add, mul_add, ← hyz.eq, add_assoc, ← add_mul, sub_add_cancel,
    ← mul_assoc, ← mul_assoc, (Commute.sub_right (Commute.refl x) hxy).eq]

theorem mul_mul_eq {R : Type*} [Ring R] [Algebra k R] {q : k} {t n x y : R}
    (hn : t * t + n = (q - 1) • t + q • 1) (htx : t * x = -y) (hxt : x * t = -y)
    (hxy : Commute x y) : x * n * x = (q • x + y) * (x - y) := by
  have h : x * (t * t) * x = y * y := by
    rw [mul_assoc, mul_assoc, htx, ← mul_assoc, hxt, neg_mul_neg]
  rw [← eq_sub_iff_add_eq'] at hn
  rw [hn, mul_sub, sub_mul, h, mul_add, add_mul, mul_smul_comm, hxt, mul_smul_comm, mul_one,
    smul_mul_assoc, smul_mul_assoc, neg_mul, add_mul, smul_mul_assoc, mul_sub, mul_sub, hxy.eq]
  module

theorem comp_comp_eq {C : Type*} [Category C] [Preadditive C] [Linear k C] {A B : C}
    {t : A ⟶ B} {t' : B ⟶ A} {x g h : End A} {x' h' : End B} {s s' : k} {p p' : Prop}
    [Decidable p] [Decidable p'] (hx : t ≫ End.asHom x' = -(End.asHom x ≫ t))
    (hh : t ≫ End.asHom h' = End.asHom g ≫ t) (hn : x * (show End A from t ≫ t') * x = -(g * h))
    (hgh : Commute g h) (hxh : Commute x h) (hp : ¬ p → IsUnit g ∧ IsUnit h')
    (hp' : ¬ p' → IsUnit h) :
    (t ≫ if p then s • x' else x' * Ring.inverse h') ≫ t' ≫
        (if p' then s' • x else x * Ring.inverse h) =
      (if p then s • g else 1 : End A) ≫ (if p' then s' • h else 1 : End A) := by
  obtain ⟨w, hw, hw'⟩ : ∃ w : End A, (t ≫ if p then s • x' else x' * Ring.inverse h') =
      -(End.asHom w ≫ End.asHom x ≫ t) ∧ g * w = if p then s • g else 1 := by
    by_cases hp0 : p
    · refine ⟨s • 1, ?_, ?_⟩
      · rw [if_pos hp0]
        change t ≫ (s • End.asHom x') = -((s • 𝟙 A) ≫ End.asHom x ≫ t)
        rw [Linear.comp_smul, hx, Linear.smul_comp, Category.id_comp, smul_neg]
      · rw [if_pos hp0, mul_smul_comm, mul_one]
    · obtain ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩ := hp hp0
      refine ⟨↑u⁻¹, ?_, ?_⟩
      · have h3 : End.asHom (↑u⁻¹ : End A) ≫ t = t ≫ End.asHom (↑v⁻¹ : End B) := by
          have h4 : (End.asHom (v : End B)) ≫ End.asHom (↑v⁻¹ : End B) = 𝟙 B := v.inv_mul
          have h5 : (End.asHom (↑u⁻¹ : End A)) ≫ End.asHom (u : End A) = 𝟙 A := u.mul_inv
          calc _ = End.asHom (↑u⁻¹ : End A) ≫ t ≫ (End.asHom (v : End B)) ≫
                End.asHom (↑v⁻¹ : End B) := by rw [h4, Category.comp_id]
            _ = _ := by rw [reassoc_of% hh, reassoc_of% h5]
        rw [if_neg hp0, Ring.inverse_unit]
        change t ≫ End.asHom (↑v⁻¹ : End B) ≫ End.asHom x' = _
        rw [← reassoc_of% h3, hx, Preadditive.comp_neg]
      · rw [if_neg hp0]
        exact u.mul_inv
  obtain ⟨v, hv, hv'⟩ : ∃ v : End A, (if p' then s' • x else x * Ring.inverse h) = v * x ∧
      v * h = if p' then s' • h else 1 := by
    by_cases hp0 : p'
    · exact ⟨s' • 1, by rw [if_pos hp0, smul_mul_assoc, one_mul], by
        rw [if_pos hp0, smul_mul_assoc, one_mul]⟩
    · obtain ⟨u, rfl⟩ := hp' hp0
      exact ⟨↑u⁻¹, by rw [if_neg hp0, Ring.inverse_unit, hxh.units_inv_right.eq], by
        rw [if_neg hp0, u.inv_mul]⟩
  rw [hw, hv, ← hw', ← hv']
  have h3 : v * (x * (show End A from t ≫ t') * x) * w = -(v * h * (g * w)) := by
    rw [hn, hgh.eq]
    noncomm_ring
  have h4 : End.asHom w ≫ End.asHom x ≫ t ≫ t' ≫ End.asHom x ≫ End.asHom v =
      v * (x * (show End A from t ≫ t') * x) * w := by
    simp only [End.mul_def, Category.assoc]
  rw [Preadditive.neg_comp]
  simp only [Category.assoc]
  exact (neg_eq_iff_eq_neg.2 (h4.trans h3))

section Relation

variable {T : E ⋙ E ⟶ E ⋙ E} {q α β : k} (hT : T ≫ T = (q - 1) • T + q • 𝟙 _)
  (h1 : Functor.whiskerLeft E X ≫ T - T ≫ Functor.whiskerRight X E =
    α • 𝟙 _ + β • Functor.whiskerLeft E X)
  (h2 : Functor.whiskerRight X E ≫ T - T ≫ Functor.whiskerLeft E X =
    -(α • 𝟙 _ + β • Functor.whiskerLeft E X))

theorem entry_add_smul (a b c e : I) : entry d (α • 𝟙 _ + β • Functor.whiskerLeft E X) a b c e =
    (α • 𝟙 _ + β • End.asHom (xOut d a b)) ≫ entry d (𝟙 _) a b c e := by
  rw [Preadditive.add_comp, Linear.smul_comp, Linear.smul_comp, xOut_comp_entry, Category.id_comp,
    Category.comp_id]
  simp only [entry, Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul]

include h1 in
theorem xOut_comp_entry_sub (a b c e : I) :
    End.asHom (xOut d a b) ≫ entry d T a b c e - entry d T a b c e ≫ End.asHom (xIn d c e) =
      (α • 𝟙 _ + β • End.asHom (xOut d a b)) ≫ entry d (𝟙 _) a b c e := by
  rw [xOut_comp_entry, entry_comp_xIn, ← entry_add_smul, ← h1]
  simp only [entry, ← Preadditive.comp_sub, ← Preadditive.sub_comp]

include h2 in
theorem xIn_comp_entry_sub (a b c e : I) :
    End.asHom (xIn d a b) ≫ entry d T a b c e - entry d T a b c e ≫ End.asHom (xOut d c e) =
      -((α • 𝟙 _ + β • End.asHom (xOut d a b)) ≫ entry d (𝟙 _) a b c e) := by
  rw [xIn_comp_entry, entry_comp_xOut, ← entry_add_smul, ← neg_eq_iff_eq_neg.2 h2]
  simp only [entry, ← Preadditive.comp_sub, ← Preadditive.sub_comp, Preadditive.neg_comp,
    Preadditive.comp_neg, neg_neg]

include h1 h2 in
theorem entry_eq_zero [E.Linear k] {a b c e : I} (h : (c, e) ≠ (a, b)) (h' : (c, e) ≠ (b, a)) :
    entry d T a b c e = 0 := by
  have h0 := entry_id_of_ne d (a := a) (b := b) (c := c) (e := e) (by grind)
  have h3 := xOut_comp_entry_sub d h1 a b c e
  have h4 := xIn_comp_entry_sub d h2 a b c e
  rw [h0, comp_zero, sub_eq_zero] at h3
  rw [h0, comp_zero, neg_zero, sub_eq_zero] at h4
  by_cases hae : a = e
  · exact eq_zero_of_xIn_comp_eq d (by grind) h4
  · exact eq_zero_of_xOut_comp_eq d hae h3

include h1 in
/-- The part of `T` from `E_a E_b` to itself. -/
theorem entry_mul_dx [E.Linear k] {a b : I} (h : a ≠ b) :
    (show End (d.part b ⋙ d.part a) from entry d T a b a b) * d.dx a b 1 =
        -(α • 1 + β • xOut d a b) ∧
      d.dx a b 1 * (show End (d.part b ⋙ d.part a) from entry d T a b a b) =
        -(α • 1 + β • xOut d a b) := by
  have h3 := xOut_comp_entry_sub d h1 a b a b
  rw [entry_id, Category.comp_id] at h3
  have hc := commute_xIn_xOut d a b
  have hy : Commute (xOut d a b) (α • 1 + β • xOut d a b) :=
    ((Commute.one_right _).smul_right α).add_right ((Commute.refl _).smul_right β)
  have hy' : Commute (xIn d a b) (α • 1 + β • xOut d a b) :=
    ((Commute.one_right _).smul_right α).add_right (hc.smul_right β)
  rw [dx_one]
  exact ⟨eq_neg_of_add_eq_zero_left (eq_zero_of_xOut_comp_eq d h (mul_sub_add_mul h3 hc hy')),
    eq_neg_of_add_eq_zero_left (eq_zero_of_xOut_comp_eq d h (sub_mul_add_mul h3 hc hy))⟩

include h1 in
theorem tRes_comp_xIn {i j : I} (h : i ≠ j) :
    d.tRes T i j ≫ End.asHom (xIn d j i) = End.asHom (xOut d i j) ≫ d.tRes T i j := by
  have h3 := xOut_comp_entry_sub d h1 i j j i
  rw [entry_id_of_ne d (.inl h), comp_zero, sub_eq_zero] at h3
  exact h3.symm

include h2 in
theorem tRes_comp_xOut {i j : I} (h : i ≠ j) :
    d.tRes T i j ≫ End.asHom (xOut d j i) = End.asHom (xIn d i j) ≫ d.tRes T i j := by
  have h3 := xIn_comp_entry_sub d h2 i j j i
  rw [entry_id_of_ne d (.inl h), comp_zero, neg_zero, sub_eq_zero] at h3
  exact h3.symm

include h1 h2 in
theorem tRes_comp_dx {i j : I} (hij : i ≠ j) (c : k) :
    d.tRes T i j ≫ End.asHom (d.dx j i c) =
      End.asHom (c • xOut d i j - xIn d i j) ≫ d.tRes T i j := by
  change d.tRes T i j ≫ (c • End.asHom (xIn d j i) - End.asHom (xOut d j i)) =
    (c • End.asHom (xOut d i j) - End.asHom (xIn d i j)) ≫ d.tRes T i j
  rw [Preadditive.comp_sub, Preadditive.sub_comp, Linear.comp_smul, Linear.smul_comp,
    tRes_comp_xIn d h1 hij, tRes_comp_xOut d h2 hij]

include hT h1 h2 in
/-- The two parts of `T` between `E_i E_j` and `E_j E_i`. -/
theorem dx_mul_tRes_mul_dx [E.Additive] [E.Linear k] {i j : I} (h : i ≠ j) :
    d.dx i j 1 * (show End (d.part j ⋙ d.part i) from d.tRes T i j ≫ d.tRes T j i) * d.dx i j 1 =
      (q • d.dx i j 1 + (α • 1 + β • xOut d i j)) * (d.dx i j 1 - (α • 1 + β • xOut d i j)) := by
  obtain ⟨h3, h4⟩ := entry_mul_dx d h1 h
  have h5 := entry_comp d T T h fun c e => entry_eq_zero d h1 h2
  refine mul_mul_eq ?_ h3 h4 ?_
  · refine h5.symm.trans ?_
    rw [hT]
    have h6 := entry_id d i j
    simp only [entry] at h6
    simp only [entry, Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp,
      Linear.comp_smul, h6]
    rfl
  · rw [dx_one]
    have hc := commute_xIn_xOut d i j
    exact ((Commute.one_right _).smul_right α).add_right
      ((hc.sub_left (Commute.refl _)).smul_right β)

end Relation

variable {T : E ⋙ E ⟶ E ⋙ E}

theorem relations_of_degenerate (h : IsHeckeAction (.degenerate : HeckeType k) X T) :
    T ≫ T = ((1 : k) - 1) • T + (1 : k) • 𝟙 _ ∧
      Functor.whiskerLeft E X ≫ T - T ≫ Functor.whiskerRight X E =
        (1 : k) • 𝟙 _ + (0 : k) • Functor.whiskerLeft E X ∧
      Functor.whiskerRight X E ≫ T - T ≫ Functor.whiskerLeft E X =
        -((1 : k) • 𝟙 _ + (0 : k) • Functor.whiskerLeft E X) := by
  obtain ⟨ρ, hX, hT⟩ := h 2
  have h1 : ρ (.T k 0 * .T k 0) = ρ 1 :=
    congrArg ρ ((map_mul _ _ _).symm.trans ((RingQuot.mkAlgHom_rel k (.sq 0)).trans (map_one _)))
  have hr : ∀ a, DegenerateAffineHecke.T k 0 * .X k a - .X k (QuiverHecke.sw 0 a) * .T k 0 =
      if a = QuiverHecke.lft 0 then -1 else if a = QuiverHecke.rgt 0 then 1 else 0 := fun a => by
    have := RingQuot.mkAlgHom_rel k (DegenerateAffineHecke.Rel.mixed (k := k) (n := 2) 0 a)
    rw [map_sub, map_mul, map_mul] at this
    refine this.trans ?_
    split_ifs <;> simp
  have h2 : ρ (.T k 0 * .X k 1 - .X k 0 * .T k 0) = ρ 1 := congrArg ρ (hr 1)
  have h3 : ρ (.T k 0 * .X k 0 - .X k 1 * .T k 0) = ρ (-1) := congrArg ρ (hr 0)
  rw [map_mul, hT, map_one] at h1
  rw [map_sub, map_mul, map_mul, hT, hX, hX, map_one] at h2
  rw [map_sub, map_mul, map_mul, hT, hX, hX, map_neg, map_one] at h3
  simp only [sub_self, zero_smul, one_smul, zero_add, add_zero]
  exact ⟨h1, h2, h3⟩

theorem relations_of_affine {q : k} (h : IsHeckeAction (.affine q) X T) :
    T ≫ T = (q - 1) • T + q • 𝟙 _ ∧ Functor.whiskerLeft E X ≫ T - T ≫ Functor.whiskerRight X E =
        (0 : k) • 𝟙 _ + (q - 1) • Functor.whiskerLeft E X ∧
      Functor.whiskerRight X E ≫ T - T ≫ Functor.whiskerLeft E X =
        -((0 : k) • 𝟙 _ + (q - 1) • Functor.whiskerLeft E X) := by
  obtain ⟨hq, -, h⟩ := h
  obtain ⟨-, -, h1, -, -, h2, -⟩ := h 2
  let t : End (E ⋙ E) := T
  let x : End (E ⋙ E) := Functor.whiskerRight X E
  let y : End (E ⋙ E) := Functor.whiskerLeft E X
  have h1 : (t + 1) * (t - algebraMap k _ q) = 0 := h1 0
  have h2 : t * x * t = q • y := (h2 0).trans (Algebra.smul_def q y).symm
  have h3 : t * t = (q - 1) • t + q • 1 := by
    rw [Algebra.algebraMap_eq_smul_one, mul_sub, add_mul, one_mul, mul_smul_comm, mul_one] at h1
    rw [← sub_eq_zero, ← h1]
    module
  have h4 : q • (t * y - x * t) = q • (q - 1) • y := by
    have : t * (q • y) = (q - 1) • q • y + q • (x * t) := by
      rw [← h2, mul_assoc, ← mul_assoc, h3, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul]
    rw [smul_sub, ← mul_smul_comm, this]
    module
  have h5 : q • (t * x - y * t) = q • -((q - 1) • y) := by
    have : q • y * t = (q - 1) • q • y + q • (t * x) := by
      rw [← h2, mul_assoc, h3, mul_add, mul_smul_comm, mul_smul_comm, mul_one]
    rw [smul_sub, ← smul_mul_assoc q y, this]
    module
  rw [zero_smul, zero_add]
  exact ⟨h3, smul_right_injective _ hq h4, smul_right_injective _ hq h5⟩

/-- `E_a x_b` on `E_a E_b`. -/
abbrev dotIn (q : kˣ) (a b : I) : End (d.part b ⋙ d.part a) :=
  Functor.whiskerRight (End.asHom (d.x q b)) (d.part a)

/-- `x_a E_b` on `E_a E_b`. -/
abbrev dotOut (q : kˣ) (a b : I) : End (d.part b ⋙ d.part a) :=
  Functor.whiskerLeft (d.part b) (End.asHom (d.x q a))

theorem dotIn_one [E.Linear k] (a b : I) : dotIn d 1 a b = xIn d a b - (b : k) • 1 := by
  have := linear_part d a
  rw [dotIn, EigenDecomposition.x, if_pos Units.val_one]
  refine NatTrans.ext (funext fun M => ?_)
  change (d.part a).map ((d.res b).app M - (b : k) • 𝟙 _) =
    (d.part a).map ((d.res b).app M) - (b : k) • 𝟙 ((d.part a).obj ((d.part b).obj M))
  rw [Functor.map_sub, Functor.map_smul, CategoryTheory.Functor.map_id]

theorem dotOut_one (a b : I) : dotOut d 1 a b = xOut d a b - (a : k) • 1 := by
  rw [dotOut, EigenDecomposition.x, if_pos Units.val_one]
  rfl

theorem dotIn_of_ne_one [E.Linear k] {q : kˣ} (hq : (q : k) ≠ 1) (a b : I) :
    dotIn d q a b = (b : k)⁻¹ • xIn d a b - 1 := by
  have := linear_part d a
  rw [dotIn, EigenDecomposition.x, if_neg hq]
  refine NatTrans.ext (funext fun M => ?_)
  change (d.part a).map ((b : k)⁻¹ • (d.res b).app M - 𝟙 _) =
    (b : k)⁻¹ • (d.part a).map ((d.res b).app M) - 𝟙 ((d.part a).obj ((d.part b).obj M))
  rw [Functor.map_sub, Functor.map_smul, CategoryTheory.Functor.map_id]

theorem dotOut_of_ne_one {q : kˣ} (hq : (q : k) ≠ 1) (a b : I) :
    dotOut d q a b = (a : k)⁻¹ • xOut d a b - 1 := by
  rw [dotOut, EigenDecomposition.x, if_neg hq]
  rfl

open scoped Classical in
/-- The crossings satisfy relation (1) of the quiver Hecke algebra of type `A`, for `q = 1`. -/
theorem tau_comp_tau_degenerate [E.Additive] [E.Linear k]
    (h : IsHeckeAction (.degenerate : HeckeType k) X T) {i j : I} (hij : i ≠ j) :
    d.tau T 1 i j ≫ d.tau T 1 j i =
      (if (j : k) = i + 1 then dotOut d 1 i j - dotIn d 1 i j else 1 : End _) ≫
        (if (i : k) = j + 1 then dotIn d 1 i j - dotOut d 1 i j else 1 : End _) := by
  obtain ⟨hT, h1, h2⟩ := relations_of_degenerate h
  have h3 := dx_mul_tRes_mul_dx d hT h1 h2 hij
  have hx : d.tRes T i j ≫ End.asHom (d.dx j i 1) = -(End.asHom (d.dx i j 1) ≫ d.tRes T i j) := by
    rw [tRes_comp_dx d h1 h2 hij, one_smul, ← neg_sub, ← dx_one]
    exact Preadditive.neg_comp _ _
  have h4 := comp_comp_eq (t := d.tRes T i j) (t' := d.tRes T j i) (x := d.dx i j 1)
    (x' := d.dx j i 1) (g := 1 - d.dx i j 1) (h := d.dx i j 1 + 1) (h' := d.dx j i 1 + 1)
    (s := (1 : k)) (s' := (1 : k)) (p := (j : k) = i + 1) (p' := (i : k) = j + 1)
    hx
    (by
      change d.tRes T i j ≫ (End.asHom (d.dx j i 1) + 𝟙 _) = (𝟙 _ - End.asHom (d.dx i j 1)) ≫ _
      rw [Preadditive.comp_add, hx, Preadditive.sub_comp, Category.comp_id, Category.id_comp,
        neg_add_eq_sub])
    (by rw [h3, one_smul, one_smul, zero_smul, add_zero]; noncomm_ring)
    ((Commute.one_left _).sub_left ((Commute.refl (d.dx i j 1)).add_right (Commute.one_right _)))
    ((Commute.refl _).add_right (Commute.one_right _))
    (fun hp => ⟨by
      have := (isUnit_dx_add d i j 1 (-1) fun h0 => hp (by linear_combination h0)).neg
      rwa [map_neg, map_one, neg_add, neg_neg, neg_add_eq_sub] at this, by
      have := isUnit_dx_add d j i 1 1 fun h0 => hp (by linear_combination -h0)
      rwa [map_one] at this⟩)
    (fun hp => by
      have := isUnit_dx_add d i j 1 1 fun h0 => hp (by linear_combination -h0)
      rwa [map_one] at this)
  have hg : (j : k) = i + 1 → dotOut d 1 i j - dotIn d 1 i j = 1 - d.dx i j 1 := fun h0 => by
    rw [dotOut_one, dotIn_one, dx_one, h0]
    module
  have hh : (i : k) = j + 1 → dotIn d 1 i j - dotOut d 1 i j = d.dx i j 1 + 1 := fun h0 => by
    rw [dotOut_one, dotIn_one, dx_one, h0]
    module
  rw [EigenDecomposition.tau, dif_neg hij, if_pos Units.val_one, EigenDecomposition.tau,
    dif_neg hij.symm, if_pos Units.val_one, if_ctx_congr Iff.rfl hg fun _ => rfl,
    if_ctx_congr Iff.rfl hh fun _ => rfl]
  simpa only [one_smul] using h4

open scoped Classical in
/-- The crossings satisfy relation (1) of the quiver Hecke algebra of type `A`, for `q ≠ 1`. -/
theorem tau_comp_tau_affine [E.Additive] [E.Linear k] {q : kˣ}
    (h : IsHeckeAction (.affine (q : k)) X T) {i j : I} (hij : i ≠ j) :
    d.tau T q i j ≫ d.tau T q j i =
      (if (j : k) = q * i then dotOut d q i j - dotIn d q i j else 1 : End _) ≫
        (if (i : k) = q * j then dotIn d q i j - dotOut d q i j else 1 : End _) := by
  obtain ⟨hT, h1, h2⟩ := relations_of_affine h
  have h3 := dx_mul_tRes_mul_dx d hT h1 h2 hij
  have hx : d.tRes T i j ≫ End.asHom (d.dx j i 1) = -(End.asHom (d.dx i j 1) ≫ d.tRes T i j) := by
    rw [tRes_comp_dx d h1 h2 hij, one_smul, ← neg_sub, ← dx_one]
    exact Preadditive.neg_comp _ _
  have hq := h.2.1
  have hdx : d.dx i j q = (q : k) • xIn d i j - xOut d i j := rfl
  have hc := commute_xIn_xOut d i j
  have h4 := comp_comp_eq (t := d.tRes T i j) (t' := d.tRes T j i) (x := d.dx i j 1)
    (x' := d.dx j i 1) (g := (q : k) • xOut d i j - xIn d i j) (h := d.dx i j q) (h' := d.dx j i q)
    (s := (q : k)⁻¹ * (i : k)⁻¹) (s' := (q : k)⁻¹ * (j : k)⁻¹) (p := (j : k) = q * i)
    (p' := (i : k) = q * j) hx (tRes_comp_dx d h1 h2 hij q)
    (by
      rw [h3, zero_smul, zero_add, dx_one, hdx]
      simp only [mul_sub, sub_mul, add_mul, smul_mul_assoc, mul_smul_comm, smul_sub, hc.eq]
      module)
    (((hc.symm.smul_left _).smul_right _).sub_right ((Commute.refl _).smul_left _) |>.sub_left
      (((Commute.refl _).smul_right _).sub_right hc))
    (dx_one d i j ▸ (((Commute.refl _).smul_right _).sub_right hc).sub_left
      ((hc.symm.smul_right _).sub_right (Commute.refl _)))
    (fun hp => ⟨by
      have := (isUnit_dx_add d i j (q : k)⁻¹ 0 fun h0 => hp (by
        have := q.ne_zero
        field_simp at h0
        linear_combination h0)).smul (-q)
      rw [map_zero, add_zero] at this
      convert this using 1
      rw [EigenDecomposition.dx, Units.smul_def, Units.val_neg, neg_smul, smul_sub, smul_smul,
        mul_inv_cancel₀ q.ne_zero, one_smul, neg_sub], by
      have := isUnit_dx_add d j i q 0 fun h0 => hp (by linear_combination -h0)
      rwa [map_zero, add_zero] at this⟩)
    (fun hp => by
      have := isUnit_dx_add d i j q 0 fun h0 => hp (by linear_combination -h0)
      rwa [map_zero, add_zero] at this)
  have hg : (j : k) = q * i → dotOut d q i j - dotIn d q i j =
      ((q : k)⁻¹ * (i : k)⁻¹) • ((q : k) • xOut d i j - xIn d i j) := fun h0 => by
    rw [dotOut_of_ne_one d hq, dotIn_of_ne_one d hq, h0, sub_sub_sub_cancel_right, smul_sub,
      smul_smul, mul_right_comm, inv_mul_cancel₀ q.ne_zero, one_mul, mul_inv]
  have hh : (i : k) = q * j → dotIn d q i j - dotOut d q i j =
      ((q : k)⁻¹ * (j : k)⁻¹) • d.dx i j q := fun h0 => by
    rw [dotOut_of_ne_one d hq, dotIn_of_ne_one d hq, h0, hdx, sub_sub_sub_cancel_right, smul_sub,
      smul_smul, mul_right_comm, inv_mul_cancel₀ q.ne_zero, one_mul, mul_inv]
  rw [EigenDecomposition.tau, dif_neg hij, if_neg hq, EigenDecomposition.tau,
    dif_neg hij.symm, if_neg hq, if_ctx_congr Iff.rfl hg fun _ => rfl,
    if_ctx_congr Iff.rfl hh fun _ => rfl]
  exact h4

theorem inverse_mul_sub_mul {R : Type*} [Ring R] [Algebra k R] {t x y u : R} {c : k}
    (hu : IsUnit u) (hux : Commute u x) (h : t * y - x * t + c • (x - y) = u) :
    Ring.inverse u * (t - algebraMap k R c) * y - x * (Ring.inverse u * (t - algebraMap k R c)) =
      1 := by
  obtain ⟨u, rfl⟩ := hu
  rw [Ring.inverse_unit, ← mul_assoc x, ← hux.units_inv_left.eq, mul_assoc, mul_assoc, ← mul_sub,
    ← u.inv_mul, ← h, Algebra.algebraMap_eq_smul_one]
  congr 1
  rw [sub_mul, mul_sub, smul_one_mul, mul_smul_one]
  module

/-- The crossing on `E_i E_i` satisfies relation (3) of the quiver Hecke algebra, for `q = 1`. -/
theorem tauSelf_mul_dotOut_degenerate [E.Linear k]
    (h : IsHeckeAction (.degenerate : HeckeType k) X T) (i : I) :
    d.tauSelf T 1 i * dotOut d 1 i i - dotIn d 1 i i * d.tauSelf T 1 i = 1 := by
  obtain ⟨-, h1, -⟩ := relations_of_degenerate h
  have h3 := xOut_comp_entry_sub d h1 i i i i
  rw [entry_id, Category.comp_id, one_smul, zero_smul, add_zero] at h3
  have hu := isUnit_dx_add d i i 1 1 (by simp)
  rw [map_one, dx_one] at hu
  have := inverse_mul_sub_mul (t := (show End _ from d.tRes T i i)) (x := xIn d i i)
    (y := xOut d i i) (c := (1 : k)) hu
    (((Commute.refl _).sub_left (commute_xIn_xOut d i i).symm).add_left (Commute.one_left _))
    (by rw [one_smul, add_comm]; exact congrArg _ h3)
  refine Eq.trans ?_ this
  rw [dotOut_one, dotIn_one, EigenDecomposition.tauSelf, if_pos Units.val_one, dx_one, map_one,
    mul_sub _ (xOut d i i), sub_mul (xIn d i i), mul_smul_one, smul_one_mul,
    sub_sub_sub_cancel_right]

/-- The crossing on `E_i E_i` satisfies relation (3) of the quiver Hecke algebra, for `q ≠ 1`. -/
theorem tauSelf_mul_dotOut_affine [E.Linear k] {q : kˣ} (h : IsHeckeAction (.affine (q : k)) X T)
    (i : I) (hi : (i : k) ≠ 0) :
    d.tauSelf T q i * dotOut d q i i - dotIn d q i i * d.tauSelf T q i = 1 := by
  obtain ⟨-, h1, -⟩ := relations_of_affine h
  have hq := h.2.1
  have h3 := xOut_comp_entry_sub d h1 i i i i
  rw [entry_id, Category.comp_id, zero_smul, zero_add] at h3
  have hu := isUnit_dx_add d i i q 0 (by
    rw [add_zero, ← sub_one_mul]
    exact mul_ne_zero (sub_ne_zero.2 hq) hi)
  rw [map_zero, add_zero] at hu
  have := inverse_mul_sub_mul (t := (show End _ from d.tRes T i i)) (x := xIn d i i)
    (y := xOut d i i) (c := (q : k)) hu
    (((Commute.refl _).smul_left _).sub_left (commute_xIn_xOut d i i).symm)
    ((congrArg (· + (q : k) • (xIn d i i - xOut d i i)) h3).trans (by
      change ((q : k) - 1) • xOut d i i + (q : k) • (xIn d i i - xOut d i i) =
        (q : k) • xIn d i i - xOut d i i
      module))
  refine Eq.trans ?_ this
  rw [dotOut_of_ne_one d hq, dotIn_of_ne_one d hq, EigenDecomposition.tauSelf, if_neg hq, mul_sub,
    sub_mul, mul_one, one_mul, sub_sub_sub_cancel_right, smul_mul_smul_comm, smul_mul_smul_comm,
    mul_inv_cancel₀ hi, inv_mul_cancel₀ hi, one_smul, one_smul]

end Crossing

def eigenDecompositionZero :
    EigenDecomposition (𝟭 (ModuleCat.{0} ℚ)) 0 ({0} : Set ℚ) where
  part _ := 𝟭 _
  incl _ := 𝟙 _
  proj _ := 𝟙 _
  incl_proj _ := Category.comp_id _
  incl_proj_of_ne i j h := absurd (Subsingleton.elim i j) h
  sum_eq _ := ⟨Finset.univ, by simp⟩
  diag i j h := absurd (Subsingleton.elim i j) h
  eigen i M := by
    obtain ⟨i, hi⟩ := i
    rw [Set.mem_singleton_iff] at hi
    subst hi
    simp

section TypeA

variable {k : Type*} [Field k] {V : Type*} [Category V] [Abelian V] [Linear k V]

omit [Linear k V] in
theorem isWeightDecomposition_single {L : Type*} [DecidableEq L] (l₀ : L) :
    IsWeightDecomposition V (fun l : L => if l = l₀ then ⊤ else fun M => IsZero M) := by
  refine ⟨fun l μ hlμ M N hM hN f => ?_, fun M => ⟨{l₀}, fun _ => M, fun ⟨l, hl⟩ => ?_, ?_⟩⟩
  · by_cases hl : l = l₀
    · have hμ : μ ≠ l₀ := fun h => hlμ (hl.trans h.symm)
      simp only [if_neg hμ] at hN
      exact hN.eq_of_tgt _ _
    · simp only [if_neg hl] at hM
      exact hM.eq_of_src _ _
  · rw [Finset.mem_singleton] at hl
    subst hl
    rw [if_pos rfl]
    trivial
  · have : Unique ({l₀} : Finset L) := ⟨⟨⟨l₀, Finset.mem_singleton_self _⟩⟩, fun ⟨l, hl⟩ =>
      Subtype.ext (Finset.mem_singleton.1 hl)⟩
    exact ⟨(coproductUniqueIso (fun _ : ({l₀} : Finset L) => M)).symm⟩

omit [Linear k V] in
theorem not_isWeightDecomposition_top {L : Type*} {l μ : L} (hlμ : l ≠ μ) {M : V}
    (hM : ¬ IsZero M) : ¬ IsWeightDecomposition V (fun _ : L => ⊤) := fun h =>
  hM ((IsZero.iff_id_eq_zero M).2 (h.1 l μ hlμ M M trivial trivial (𝟙 M)))

end TypeA

section CRTest

variable {k : Type*} [Field k] {V : Type*} [Category V] [Abelian V] [Linear k V]

theorem isLocallyFiniteSlTwo_of_mem {K : Type*} [AddCommGroup K] {e f : AddMonoid.End K}
    (hhe : (e * f - f * e) * e - e * (e * f - f * e) = 2 • e)
    (hhf : (e * f - f * e) * f - f * (e * f - f * e) = -(2 • f))
    (h : ∀ v, v ∈ locFinSubgroup e f) : IsLocallyFiniteSlTwo e f := by
  refine ⟨hhe, hhf, fun v => ?_⟩
  obtain ⟨s, hv, hs⟩ := h v
  refine ⟨AddSubgroup.closure s, ⟨s, rfl⟩, hv, fun w hw => ?_⟩
  have key : ∀ g : AddMonoid.End K, (∀ x ∈ s, g x ∈ AddSubgroup.closure (s : Set K)) →
      g w ∈ AddSubgroup.closure (s : Set K) := fun g hg =>
    (AddSubgroup.closure_le ((AddSubgroup.closure (s : Set K)).comap (g : K →+ K))).2
      (fun x hx => hg x hx) hw
  exact ⟨key e fun x hx => (hs x hx).1, key f fun x hx => (hs x hx).2⟩

theorem proj_incl_single {i₀ : k} {G : V ⥤ V} {Y : G ⟶ G}
    (d : EigenDecomposition G Y ({i₀} : Set k)) (M : V) :
    (d.proj ⟨i₀, rfl⟩).app M ≫ (d.incl ⟨i₀, rfl⟩).app M = 𝟙 _ := by
  obtain ⟨s, hs⟩ := d.sum_eq M
  rcases s.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
  · rw [Finset.sum_empty] at hs
    rw [← hs, ← Category.comp_id ((d.proj _).app M ≫ _), ← hs]
    simp
  · have hj' : j = ⟨i₀, rfl⟩ := Subsingleton.elim _ _
    have : s = {⟨i₀, rfl⟩} := Finset.eq_singleton_iff_unique_mem.2
      ⟨hj' ▸ hj, fun x _ => Subsingleton.elim _ _⟩
    rw [this, Finset.sum_singleton, NatTrans.comp_app] at hs
    exact hs

def partIsoSingle {i₀ : k} {G : V ⥤ V} {Y : G ⟶ G}
    (d : EigenDecomposition G Y ({i₀} : Set k)) (M : V) :
    (d.part ⟨i₀, rfl⟩).obj M ≅ G.obj M where
  hom := (d.incl ⟨i₀, rfl⟩).app M
  inv := (d.proj ⟨i₀, rfl⟩).app M
  hom_inv_id := by rw [← NatTrans.comp_app, d.incl_proj, NatTrans.id_app]
  inv_hom_id := proj_incl_single d M

theorem isIso_sigma_ι_of_simple {ι : Type*} [Finite ι] (N : ι → V) (S : V) [Simple S]
    (e : S ≅ ∐ N) (l : ι) (hl : ¬ IsZero (N l)) : IsIso (Sigma.ι N l ≫ e.inv) := by
  classical
  have : Mono (Sigma.ι N l) := by
    refine ⟨fun g h w => ?_⟩
    have := w =≫ Sigma.desc fun j => if hj : j = l then eqToHom (by rw [hj]) else 0
    simpa using this
  refine isIso_of_mono_of_nonzero fun h => hl ?_
  rw [IsZero.iff_id_eq_zero]
  have : Sigma.ι N l = 0 := by simpa using h =≫ e.hom
  exact (cancel_mono (Sigma.ι N l)).1 (by simp [this])

end CRTest

section Rickard

variable {V : Type*} [Category V] [Preadditive V] [HasZeroObject V]

def trivialDividedPowers (P : ℕ → V ⥤ V) : DividedPowers P (fun _ => 1) where
  obj := P
  ι _ := 𝟙 _
  π _ := 𝟙 _
  ι_π _ := Category.comp_id _
  π_ι _ := Category.comp_id _

def trivialDividedPowersId : DividedPowers (powE (𝟭 (ModuleCat.{0} ℚ))) (fun _ => 1) :=
  trivialDividedPowers _

def properDividedPowers :
    DividedPowers (fun _ => 𝟭 (ModuleCat.{0} ℚ) ⊞ 𝟭 (ModuleCat.{0} ℚ))
      (fun _ => biprod.fst ≫ biprod.inl) where
  obj _ := 𝟭 _
  ι _ := biprod.inl
  π _ := biprod.fst
  ι_π _ := biprod.inl_fst
  π_ι _ := rfl

omit [Preadditive V] [HasZeroObject V] in
theorem DividedPowers.idem {P : ℕ → V ⥤ V} {b : ∀ n, End (P n)} (D : DividedPowers P b)
    (n : ℕ) : b n ≫ b n = b n := by
  rw [← D.π_ι n, Category.assoc, ← Category.assoc (D.ι n) (D.π n) (D.ι n), D.ι_π,
    Category.id_comp]

variable {E F : V ⥤ V} (adj : E ⊣ F) {bE : ∀ n, End (powE E n)} {bF : ∀ n, End (powF F n)}
  (DE : DividedPowers (powE E) bE) (DF : DividedPowers (powF F) bF)

set_option linter.unusedSectionVars false in
theorem rickardDiff_trivial_app (M : V) :
    (rickardDiff (trivialDividedPowers (powE E)) (trivialDividedPowers (powF F)) 0 adj 0).app M =
      adj.unit.app M := by
  simp [rickardDiff, trivialDividedPowers, powE, powF]
  exact (Category.id_comp _).trans (Category.comp_id _)

theorem rickardComplex_isZero_zero
    (hd : ∀ n, rickardDiff DE DF (-2) adj n ≫ rickardDiff DE DF (-2) adj (n + 1) = 0) :
    IsZero ((rickardComplex DE DF (-2) adj hd).X 0) :=
  HomologicalComplex.isZero_extend_X _ _ _ fun i h => by
    simp only [ComplexShape.embeddingUpIntGE_f] at h
    omega

theorem rickardComplex_X_two
    (hd : ∀ n, rickardDiff DE DF (-2) adj n ≫ rickardDiff DE DF (-2) adj (n + 1) = 0) :
    Nonempty ((rickardComplex DE DF (-2) adj hd).X 2 ≅ DE.obj 2 ⋙ DF.obj 0) :=
  ⟨HomologicalComplex.extendXIso _ _ (i := 0) (by simp)⟩

end Rickard

section Total

variable {V : Type*} [Category V] [Preadditive V]
  (Θ : CochainComplex (V ⥤ V) ℤ) [∀ p, (Θ.X p).Additive] (C : CochainComplex V ℤ)

theorem rickardBicomplex_d_f (p q : ℤ) :
    ((rickardBicomplex Θ C).d p (p + 1)).f q = (Θ.d p (p + 1)).app (C.X q) := by
  dsimp only [rickardBicomplex]
  rw [CochainComplex.of_d]
  rfl

theorem rickardFunctorObj_summand [(rickardBicomplex Θ C).HasTotal (ComplexShape.up ℤ)]
    (p q : ℤ) : ∃ (i : (Θ.X p).obj (C.X q) ⟶ (rickardFunctorObj Θ C).X (p + q))
      (r : (rickardFunctorObj Θ C).X (p + q) ⟶ (Θ.X p).obj (C.X q)), i ≫ r = 𝟙 _ := by
  classical
  refine ⟨(rickardBicomplex Θ C).ιTotal (ComplexShape.up ℤ) p q (p + q) rfl,
    (rickardBicomplex Θ C).totalDesc fun p' q' _ =>
      if h : p' = p ∧ q' = q then eqToHom (by obtain ⟨rfl, rfl⟩ := h; rfl) else 0, ?_⟩
  erw [HomologicalComplex₂.ι_totalDesc]
  simp only [and_self, dite_true]
  exact eqToHom_refl _ _

theorem rickardFunctorObj_isZero [(rickardBicomplex Θ C).HasTotal (ComplexShape.up ℤ)]
    (hΘ : ∀ p, IsZero (Θ.X p)) (n : ℤ) : IsZero ((rickardFunctorObj Θ C).X n) := by
  rw [IsZero.iff_id_eq_zero]
  unfold rickardFunctorObj
  ext p q h
  have : IsZero ((Θ.X p).obj (C.X q)) := by
    rw [IsZero.iff_id_eq_zero, ← NatTrans.id_app, (hΘ p).eq_of_src (𝟙 _) 0, NatTrans.app_zero]
  exact this.eq_of_src _ _

theorem ιTotal_rickardFunctor_map {C C' : (rickardDomain Θ).FullSubcategory} (f : C ⟶ C')
    (p q : ℤ) :
    haveI : (rickardBicomplex Θ C.obj).HasTotal (ComplexShape.up ℤ) := C.property
    haveI : (rickardBicomplex Θ C'.obj).HasTotal (ComplexShape.up ℤ) := C'.property
    (rickardBicomplex Θ C.obj).ιTotal (ComplexShape.up ℤ) p q (p + q) rfl ≫
        ((rickardFunctor Θ).map f).f (p + q) =
      (Θ.X p).map (f.hom.f q) ≫
        (rickardBicomplex Θ C'.obj).ιTotal (ComplexShape.up ℤ) p q (p + q) rfl :=
  haveI : (rickardBicomplex Θ C.obj).HasTotal (ComplexShape.up ℤ) := C.property
  haveI : (rickardBicomplex Θ C'.obj).HasTotal (ComplexShape.up ℤ) := C'.property
  HomologicalComplex₂.ιTotal_map _ _ (rickardBicomplexMap Θ f.hom) _ p q _ rfl

theorem mem_rickardDomain_of_bounded [HasFiniteCoproducts V] (a b : ℤ)
    (hC : ∀ q, q < a ∨ b < q → IsZero (C.X q)) : rickardDomain Θ C := by
  classical
  intro n
  refine hasCoproduct_of_isZero_of_notMem _ ((Finset.Icc a b).image fun q =>
    (⟨(n - q, q), by simp [ComplexShape.π_def]⟩ :
      ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) ⁻¹' {n}))
    ?_
  rintro ⟨⟨p, q⟩, hpq⟩ hs
  simp only [Set.mem_preimage, ComplexShape.π_def, Set.mem_singleton_iff] at hpq
  have hq : q < a ∨ b < q := by
    by_contra hq
    refine hs (Finset.mem_image.2 ⟨q, Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩)
    ext <;> simp <;> omega
  exact (Θ.X p).map_isZero (hC q hq)

end Total

theorem single_mem_rickardDomain
    (Θ : CochainComplex (FGModuleCat.{0} ℂ ⥤ FGModuleCat.{0} ℂ) ℤ) [∀ p, (Θ.X p).Additive] :
    rickardDomain Θ ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
      (FGModuleCat.of ℂ ℂ)) :=
  mem_rickardDomain_of_bounded Θ _ 0 0 fun q hq =>
    HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)

end TwoKacMoody.SlTwo.Sanity
