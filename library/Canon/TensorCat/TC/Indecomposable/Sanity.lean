import Canon.Lemmas.TensorCat.Indecomposable.RightClosure
import Canon.Lemmas.TensorCat.Indecomposable.Triangular
import Canon.Lemmas.TensorCat.StrongFrobenius.Regular
import Canon.Lemmas.TensorCat.ZeroBimodule
import Canon.TensorCat.StrongFrobenius
import Canon.TensorCat.TC.Indecomposable
import Canon.TensorCat.TC.Vect
import Canon.TensorCat.FinBimodEnd.Sanity
import Canon.Lemmas.Checks.TensorCat.BimoduleDirectSum

/-!
# Tests for indecomposable bimodule categories

* The definition by direct sums: a bimodule category is indecomposable exactly when it is not zero
  and not equivalent to a direct sum of two nonzero bimodule categories.  So an equivalence of
  bimodule categories carries the notion along.
* The zero bimodule category is not indecomposable, and neither is that of modules over `k × k`.
* A bimodule category that is indecomposable for the left action alone is indecomposable.  For
  bimodule categories from `C` to `Vect`, which are module categories over `C`, the converse holds.
* A tensor category with simple unit is indecomposable over itself.
* Closure under the right action matters: vector spaces graded by a non-trivial group are
  decomposable over `Vect` alone and indecomposable as a bimodule category from `Vect` to
  themselves.
* Extensions link: the modules over the upper triangular matrices of size two, whose two simple
  modules are linked by an extension in one direction only, are indecomposable.
-/

noncomputable section

namespace TensorCat.IndecomposableBimoduleSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, u} k}

theorem not_isIndecomposable_zero : ¬ (FinBimodCat.zero C D).IsIndecomposable := fun h =>
  h.1.elim fun _ hm => hm (FinBimodCat.zero_isZero _)

/-- **The definition by direct sums.**  A bimodule category is indecomposable exactly when it is not
zero and is not equivalent to the direct sum of two nonzero bimodule categories: the product
category `M₁ × M₂`, on which both sides act componentwise. -/
theorem isIndecomposable_iff_forall_directSum (M : FinBimodCat k C D) :
    M.IsIndecomposable ↔ (∃ m : M.carrier, ¬ IsZero m) ∧
      ∀ (M₁ M₂ : FinBimodCat k C D) (F₁ : M ⟶ M₁) (F₂ : M ⟶ M₂),
        (F₁.toFunctor.prod' F₂.toFunctor).IsEquivalence →
          (∀ m : M₁.carrier, IsZero m) ∨ ∀ m : M₂.carrier, IsZero m :=
  Checks.BimoduleDirectSum.isIndecomposable_iff M

/-- A bimodule category to which an indecomposable one is equivalent is indecomposable. -/
theorem isIndecomposable_of_bimoduleEquivalence {M N : FinBimodCat k C D} (F : N ⟶ M)
    (hF : F.toFunctor.IsEquivalence) (h : N.IsIndecomposable) : M.IsIndecomposable := by
  rw [isIndecomposable_iff_forall_directSum] at h ⊢
  refine ⟨?_, fun M₁ M₂ F₁ F₂ hE => h.2 M₁ M₂ (F ≫ F₁) (F ≫ F₂) ?_⟩
  · obtain ⟨n, hn⟩ := h.1
    refine ⟨F.toFunctor.obj n, fun hz => hn ((IsZero.iff_id_eq_zero n).2 ?_)⟩
    exact F.toFunctor.map_injective (hz.eq_of_src _ _)
  · exact (inferInstance : (F.toFunctor ⋙ F₁.toFunctor.prod' F₂.toFunctor).IsEquivalence)

theorem isIndecomposable_of_isIndecomposableAction (M : FinBimodCat k C D)
    (h : IsIndecomposableAction C.carrier M.carrier) : M.IsIndecomposable :=
  ⟨h.1, fun P Q hP _ hQ _ => h.2 P Q hP hQ⟩

/-- The identity of a vector space is a sum of maps through the ground field. -/
theorem exists_sum_eq_id (V : FGModuleCat.{w} k) :
    ∃ (n : ℕ) (π : Fin n → (V ⟶ 𝟙_ (FGModuleCat.{w} k))) (ι : Fin n → (𝟙_ (FGModuleCat.{w} k) ⟶ V)),
      ∑ i, π i ≫ ι i = 𝟙 V := by
  let b := Module.finBasis k V
  refine ⟨_, fun i => FGModuleCat.ofHom (b.coord i),
    fun i => FGModuleCat.ofHom (LinearMap.toSpanSingleton k V (b i)), ?_⟩
  apply FGModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact (FiniteModules.sum_hom_apply _ _ _).trans (b.sum_repr x)

/-- An object without morphisms to and from `t` has none after the right action of a vector
space. -/
theorem forall_hom_eq_zero_actionObj {C : FinTensorCat.{w, w, w + 1} k}
    (M : FinBimodCat k C (FinTensorCat.vect k)) (V : (FinTensorCat.vect k).carrier)
    {m t : M.carrier} (h : ∀ f : m ⟶ t, f = 0) (h' : ∀ f : t ⟶ m, f = 0) :
    (∀ f : m ⊙ᵣ V ⟶ t, f = 0) ∧ ∀ f : t ⟶ m ⊙ᵣ V, f = 0 := by
  let F := (MonoidalRightAction.curriedAction (FinTensorCat.vect k).carrier M.carrier).flip.obj m
  have hF : F.Additive := (M.rightAction_bilinear.2 m).1
  obtain ⟨n, π, ι, hsum⟩ : ∃ (n : ℕ) (π : Fin n → (V ⟶ 𝟙_ (FinTensorCat.vect k).carrier))
      (ι : Fin n → (𝟙_ (FinTensorCat.vect k).carrier ⟶ V)), ∑ i, π i ≫ ι i = 𝟙 V :=
    exists_sum_eq_id V
  have hid : 𝟙 (m ⊙ᵣ V) = ∑ i, m ⊴ᵣ π i ≫ m ⊴ᵣ ι i :=
    (F.map_id V).symm.trans ((congrArg F.map hsum.symm).trans ((F.map_sum _ _).trans
      (Finset.sum_congr rfl fun i _ => F.map_comp _ _)))
  let e : m ⊙ᵣ 𝟙_ (FinTensorCat.vect k).carrier ≅ m := ρᵣ m
  constructor
  · intro f
    have hz (g : m ⊙ᵣ 𝟙_ (FinTensorCat.vect k).carrier ⟶ t) : g = 0 := by
      rw [← cancel_epi e.inv, h (e.inv ≫ g), comp_zero]
    rw [← Category.id_comp f, hid, Preadditive.sum_comp]
    exact Finset.sum_eq_zero fun i _ => by rw [Category.assoc, hz (m ⊴ᵣ ι i ≫ f), comp_zero]
  · intro f
    have hz (g : t ⟶ m ⊙ᵣ 𝟙_ (FinTensorCat.vect k).carrier) : g = 0 := by
      rw [← cancel_mono e.hom, h' (g ≫ e.hom), zero_comp]
    rw [← Category.comp_id f, hid, Preadditive.comp_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [← Category.assoc, hz (f ≫ m ⊴ᵣ π i), zero_comp]

/-- The source's setting.  A bimodule category from `C` to vector spaces is a module category over
`C`, and it is indecomposable exactly if this module category is: the right action of vector spaces
takes sums of copies. -/
theorem isIndecomposable_iff_isIndecomposableAction {C : FinTensorCat.{w, w, w + 1} k}
    (M : FinBimodCat k C (FinTensorCat.vect k)) :
    M.IsIndecomposable ↔ IsIndecomposableAction C.carrier M.carrier := by
  refine ⟨fun h => ⟨h.1, fun P Q hP hQ hdec h₁ h₂ => ?_⟩,
    isIndecomposable_of_isIndecomposableAction M⟩
  -- an object without morphisms to and from one class is a summand of an object of the other
  have hfac {m : M.carrier} : ∃ (p q : M.carrier) (i : m ⟶ p) (j : p ⟶ m) (i' : m ⟶ q) (j' : q ⟶ m),
      P p ∧ Q q ∧ i ≫ j + i' ≫ j' = 𝟙 m := by
    obtain ⟨p, q, b, hp, hq, ⟨hb⟩, ⟨e⟩⟩ := hdec m
    refine ⟨p, q, e.hom ≫ b.fst, b.inl ≫ e.inv, e.hom ≫ b.snd, b.inr ≫ e.inv, hp, hq, ?_⟩
    calc _ = e.hom ≫ (b.fst ≫ b.inl + b.snd ≫ b.inr) ≫ e.inv := by simp
      _ = 𝟙 m := by simp [IsBilimit.binary_total hb]
  let R (S : ObjectProperty M.carrier) : ObjectProperty M.carrier :=
    fun m => ∀ s, S s → (∀ f : m ⟶ s, f = 0) ∧ ∀ f : s ⟶ m, f = 0
  have hR {S : ObjectProperty M.carrier} (m : M.carrier) (V : (FinTensorCat.vect k).carrier)
      (hm : R S m) : R S (m ⊙ᵣ V) := fun s hs =>
    forall_hom_eq_zero_actionObj M V (hm s hs).1 (hm s hs).2
  have hPQ (p : M.carrier) (hp : P p) : R Q p := fun q hq => ⟨h₁ p q hp hq, h₂ p q hp hq⟩
  have hQP (q : M.carrier) (hq : Q q) : R P q := fun p hp => ⟨h₂ p q hp hq, h₁ p q hp hq⟩
  have hP' {m : M.carrier} (hm : R Q m) : ∃ p, P p ∧ ∃ (i : m ⟶ p) (j : p ⟶ m), i ≫ j = 𝟙 m := by
    obtain ⟨p, q, i, j, i', j', hp, hq, e⟩ := hfac (m := m)
    exact ⟨p, hp, i, j, by simpa [(hm q hq).1 i'] using e⟩
  have hQ' {m : M.carrier} (hm : R P m) : ∃ q, Q q ∧ ∃ (i : m ⟶ q) (j : q ⟶ m), i ≫ j = 𝟙 m := by
    obtain ⟨p, q, i, j, i', j', hp, hq, e⟩ := hfac (m := m)
    exact ⟨q, hq, i', j', by simpa [(hm p hp).1 i] using e⟩
  have hL {S T : ObjectProperty M.carrier}
      (hS : ∀ (X : C.carrier) (m : M.carrier), S m → S (X ⊙ₗ m)) (hST : ∀ s, S s → R T s)
      (X : C.carrier) {m : M.carrier}
      (hm : ∃ s, S s ∧ ∃ (i : m ⟶ s) (j : s ⟶ m), i ≫ j = 𝟙 m) : R T (X ⊙ₗ m) := by
    obtain ⟨s, hs, i, j, e⟩ := hm
    have e' : X ⊴ₗ i ≫ X ⊴ₗ j = 𝟙 (X ⊙ₗ m) := by
      rw [← MonoidalLeftAction.actionHomRight_comp, e, MonoidalLeftAction.actionHomRight_id]
    refine fun t ht => ⟨fun f => ?_, fun f => ?_⟩
    · rw [← Category.id_comp f, ← e', Category.assoc, (hST _ (hS X s hs) t ht).1 (X ⊴ₗ j ≫ f),
        comp_zero]
    · rw [← Category.comp_id f, ← e', ← Category.assoc, (hST _ (hS X s hs) t ht).2 (f ≫ X ⊴ₗ i),
        zero_comp]
  refine (h.2 (R Q) (R P) (fun X m hm => hL hP hPQ X (hP' hm)) hR
    (fun X m hm => hL hQ hQP X (hQ' hm)) hR (fun m => ?_) (fun p q hp hq f => ?_)
      fun p q hp hq f => ?_).imp (fun H m hm => H m (hPQ m hm)) fun H m hm => H m (hQP m hm)
  · obtain ⟨p, q, b, hp, hq, hb, e⟩ := hdec m
    exact ⟨p, q, b, hPQ p hp, hQP q hq, hb, e⟩
  · obtain ⟨p', hp', i, j, e⟩ := hP' hp
    rw [← Category.id_comp f, ← e, Category.assoc, (hq p' hp').2 (j ≫ f), comp_zero]
  · obtain ⟨p', hp', i, j, e⟩ := hP' hp
    rw [← Category.comp_id f, ← e, ← Category.assoc, (hq p' hp').1 (f ≫ i), zero_comp]

theorem isIndecomposable_regular (C : FinTensorCat.{w, v, u} k) [IsFusion k C.carrier] :
    (FinBimodCat.regular C).IsIndecomposable :=
  isIndecomposable_of_isIndecomposableAction _ (isIndecomposableAction_regular k C.carrier)

/-- **The right action counts.**  Vector spaces graded by a non-trivial finite group split as
modules over `Vect` alone, by degrees, but the right action of the category itself mixes the
degrees: as a bimodule category they are indecomposable. -/
theorem isIndecomposable_vectRegular_vecG (k : Type) [Field k]
    (G : Type) [Group G] [Finite G] [Nontrivial G] (ω : groupCohomology.mulCocycles₃ G kˣ) :
    (FusionFieldTheory.vectRegular (FinTensorCat.vecG k ω)).IsIndecomposable ∧
      ¬ IsIndecomposableAction (FinTensorCat.vect k).carrier
        (FusionFieldTheory.vectRegular (FinTensorCat.vecG k ω)).carrier := by
  have : Simple (𝟙_ (FinTensorCat.vecG k ω).carrier) :=
    IsFusion.simple_unit k (VecG k ω)
  exact ⟨FusionFieldTheory.isIndecomposable_vectRegular _,
    FusionFieldTheory.not_isIndecomposableAction_vectRegular ω⟩

/-- **An extension links its two ends.**  The modules over the upper triangular matrices of size two
are indecomposable over `Vect`.  The algebra has two simple modules without morphisms between them,
and every module is the sum of copies of one of them and of a module that has no morphism from it;
but a decomposition has no morphisms in either direction. -/
theorem isIndecomposable_triangularModules (k : Type w) [Field k] :
    (TriangularModules.modules k).IsIndecomposable := by
  obtain ⟨m, -, hm⟩ := TriangularModules.exists_linked_not_isZero k
  exact ⟨⟨m, hm⟩, fun P Q _ _ _ _ hdec h h' => TriangularModules.isZero_or_isZero
    (TriangularModules.eq_zero_or_eq_one k)
    (hdec (FGModuleCat.of _ (TriangularModules.triangular k))) h h'⟩

section Pairs

variable (k : Type w) [Field k]

open FinBimodEndSanity ModuleCat

/-- The modules on which `a` acts as the identity. -/
def fixedBy (a : k × k) : ObjectProperty (FGModuleCat.{w} (k × k)) :=
  fun m => ∀ x : m, a • x = x

theorem fixedBy_actObj (a : k × k) (m : FGModuleCat.{w} (k × k)) (V : FGModuleCat.{w} k)
    (h : ∀ x : m, a • x = x) (z : FiniteModules.actObj k m V) : a • z = z := by
  obtain ⟨z', rfl⟩ : ∃ z' : TensorProduct k m V, z' = z := ⟨z, rfl⟩
  induction z' using TensorProduct.induction_on with
  | zero => exact smul_zero (A := TensorProduct k m V) a
  | tmul x v => exact congrArg (fun y => TensorProduct.tmul k y v) (h x)
  | add z z' hz hz' => exact (smul_add a _ _).trans (congrArg₂ (· + ·) hz hz')

theorem fixedBy_hom_eq_zero {a b : k × k} (hab : a * b = 0) {p q : FGModuleCat.{w} (k × k)}
    (hp : fixedBy k a p) (hq : fixedBy k b q) (f : p ⟶ q) : f = 0 := by
  apply FGModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  calc f.hom.hom x
      = f.hom.hom (a • x) := congrArg f.hom.hom (hp x).symm
    _ = a • f.hom.hom x := map_smul _ _ _
    _ = a • b • f.hom.hom x := congrArg (a • ·) (hq _).symm
    _ = 0 := by rw [smul_smul, hab, zero_smul]

theorem exists_split (m : FGModuleCat.{w} (k × k)) :
    ∃ (p q : FGModuleCat.{w} (k × k)) (b : BinaryBicone p q),
      fixedBy k (1, 0) p ∧ fixedBy k (0, 1) q ∧ Nonempty b.IsBilimit ∧
        Nonempty (m ≅ b.pt) := by
  let e : m →ₗ[k × k] m := ((1, 0) : k × k) • LinearMap.id
  let e' : m →ₗ[k × k] m := ((0, 1) : k × k) • LinearMap.id
  let p : FGModuleCat.{w} (k × k) := FGModuleCat.of (k × k) (LinearMap.range e)
  let q : FGModuleCat.{w} (k × k) := FGModuleCat.of (k × k) (LinearMap.range e')
  have h₁ : ∀ x : LinearMap.range e, ((1, 0) : k × k) • x = x := by
    rintro ⟨_, y, rfl⟩
    exact Subtype.ext (by simp [e, smul_smul])
  have h₂ : ∀ x : LinearMap.range e', ((0, 1) : k × k) • x = x := by
    rintro ⟨_, y, rfl⟩
    exact Subtype.ext (by simp [e', smul_smul])
  let b : BinaryBicone p q :=
    { pt := m
      fst := FGModuleCat.ofHom e.rangeRestrict
      snd := FGModuleCat.ofHom e'.rangeRestrict
      inl := FGModuleCat.ofHom (LinearMap.range e).subtype
      inr := FGModuleCat.ofHom (LinearMap.range e').subtype
      inl_fst := FGModuleCat.hom_ext (LinearMap.ext fun x => h₁ x)
      inl_snd := FGModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (by
        obtain ⟨_, y, rfl⟩ := x
        change ((0, 1) : k × k) • ((1, 0) : k × k) • y = 0
        simp [smul_smul, Prod.mk_zero_zero]))
      inr_fst := FGModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (by
        obtain ⟨_, y, rfl⟩ := x
        change ((1, 0) : k × k) • ((0, 1) : k × k) • y = 0
        simp [smul_smul, Prod.mk_zero_zero]))
      inr_snd := FGModuleCat.hom_ext (LinearMap.ext fun x => h₂ x) }
  refine ⟨p, q, b, h₁, h₂, ⟨isBinaryBilimitOfTotal b ?_⟩, ⟨Iso.refl m⟩⟩
  apply FGModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change ((1, 0) : k × k) • x + ((0, 1) : k × k) • x = x
  rw [← add_smul, Prod.mk_add_mk, add_zero, zero_add]
  exact one_smul _ _

/-- The ideal of `k × k` that an element generates, as a module. -/
def ideal (a : k × k) : FGModuleCat.{w} (k × k) :=
  FGModuleCat.of (k × k)
    (LinearMap.range (a • LinearMap.id : (k × k) →ₗ[k × k] (k × k)))

theorem exists_fixedBy_not_isZero (a : k × k) (h : a * a = a) (h0 : a ≠ 0) :
    ∃ m : FGModuleCat.{w} (k × k), fixedBy k a m ∧ ¬ IsZero m := by
  refine ⟨ideal k a, fun x => ?_, fun hz => ?_⟩
  · obtain ⟨_, y, rfl⟩ := x
    refine Subtype.ext ?_
    change a * (a * y) = a * y
    rw [← mul_assoc, h]
  · have hm : a ∈ LinearMap.range (a • LinearMap.id : (k × k) →ₗ[k × k] (k × k)) :=
      ⟨1, by simp⟩
    have hz' : IsZero (ideal k a) := hz
    exact h0 (congrArg Subtype.val
      (congrArg (fun f => f.hom.hom ⟨a, hm⟩) ((IsZero.iff_id_eq_zero (ideal k a)).1 hz')))

/-- The modules over `k × k` as a bimodule category over vector spaces. -/
def pairModules : FinBimodCat k (FinTensorCat.vect k) (FinTensorCat.vect k) where
  carrier := FGModuleCat.{w} (k × k)
  leftAction := FiniteModules.vectLeftAction k (k × k)
  rightAction := FiniteModules.vectRightAction k (k × k)
  bimodule := FiniteModules.vectBimoduleCategory k (k × k)
  isFiniteAbelian := FiniteModules.isFiniteAbelian k (k × k)
  leftAction_bilinear := FiniteModules.isRightExactBilinear_vectLeftAction k (k × k)
  rightAction_bilinear := FiniteModules.isRightExactBilinear_vectRightAction k (k × k)

theorem not_isIndecomposable_pairModules : ¬ (pairModules k).IsIndecomposable := fun h => by
  have hs : ∀ (a : k × k) (V : FGModuleCat.{w} k) (m : FGModuleCat.{w} (k × k)), fixedBy k a m →
      fixedBy k a (FiniteModules.actObj k m V) :=
    fun a V m hm z => fixedBy_actObj k a m V hm z
  rcases h.2 (fixedBy k (1, 0)) (fixedBy k (0, 1))
    (fun V m hm => hs _ V m hm) (fun m V hm => hs _ V m hm)
    (fun V m hm => hs _ V m hm) (fun m V hm => hs _ V m hm)
    (exists_split k)
    (fun p q hp hq f => fixedBy_hom_eq_zero k (by simp) hp hq f)
    (fun p q hp hq f => fixedBy_hom_eq_zero k (by simp) hq hp f) with hz | hz
  · obtain ⟨m, hm, hn⟩ := exists_fixedBy_not_isZero k (1, 0) (by simp) (by simp)
    exact hn (hz m hm)
  · obtain ⟨m, hm, hn⟩ := exists_fixedBy_not_isZero k (0, 1) (by simp) (by simp)
    exact hn (hz m hm)

end Pairs

end TensorCat.IndecomposableBimoduleSanity

end
