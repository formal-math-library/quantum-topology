import Canon.TensorCat.FiniteCopower
import Canon.Lemmas.FurtherTheory.TensorCat.BasedGradedModule
import Canon.Lemmas.FurtherTheory.TensorCat.GradedCopower
import Canon.Lemmas.FurtherTheory.TensorCat.SumOfCopies
import Canon.Lemmas.TensorCat.ConjugateVect
import Canon.Lemmas.TensorCat.FiniteCopower
import Mathlib.Analysis.Complex.Basic

/-!
# Tests for copowers by finite-dimensional vector spaces

* Every linear category with finite direct sums has a copower, and it is unique.
* The tensor product of finite-dimensional spaces is a copower of spaces by themselves, and that of
  graded spaces is one of graded spaces; for a line it is the shift.
* The maps out of `V · X` are the linear maps from `V` to the maps out of `X`, naturally, and this
  alone makes a copower.  The maps have the degrees of these maps, and `V · X` is the sum of the
  shifts of `X` by the degrees of a basis of `V`.
* Tensoring after conjugation of the space, which is only semilinear, tensoring before conjugation
  of the maps, which is not naturally the identity at the line, the projection to the object, which
  is not additive in the space, and zero, which is not the identity at the line, are no copowers.
-/

namespace TensorCat.FiniteCopowerTest

open CategoryTheory FurtherTheory GradedPreadditive Limits MonoidalCategory

universe w v u

section General

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  {act : FGModuleCat.{w} k ⥤ C ⥤ C}

/-- The clauses on the space alone give the universal property back: a functor linear in each
variable that is a sum of `dim V` copies of the identity at `V` is a copower. -/
theorem isFiniteCopower_of_sums
    (h₁ : ∀ V, (act.obj V).Additive ∧ (act.obj V).Linear k)
    (h₂ : ∀ X, (act.flip.obj X).Additive ∧ (act.flip.obj X).Linear k)
    (hb : ∀ V : FGModuleCat.{w} k, ∃ b : Bicone fun _ : Fin (Module.finrank k V) => 𝟭 C,
      Nonempty b.IsBilimit ∧ Nonempty (act.obj V ≅ b.pt)) :
    IsFiniteCopower k act := by
  obtain ⟨ψ⟩ := nonempty_unitIso_of_exists_bicone hb
  obtain ⟨e, hY, hX, hV⟩ := exists_homEquiv_of_unitIso h₂ ψ
  exact ⟨h₁, h₂, hb, ⟨ψ⟩, e, hY, hX, hV, mem_homDeg_iff_of_homEquiv e hY⟩

/-- A functor that is linear in the space and the identity at the line is a copower. -/
theorem isFiniteCopower_of_unitIso
    (h : ∀ X, (act.flip.obj X).Additive ∧ (act.flip.obj X).Linear k)
    (ψ : act.obj (FGModuleCat.of k k) ≅ 𝟭 C) : IsFiniteCopower k act :=
  isFiniteCopower_of_sums (additive_linear_of_unitIso (fun X => (h X).1) ψ) h
    (exists_bicone_of_unitIso (fun X => (h X).1) ψ)

/-- A copower is the universal property and nothing more: natural isomorphisms between the maps out
of `V · X` and the linear maps from `V` to the maps out of `X` give the other clauses, linearity,
the sum of `dim V` copies and the identity at the line. -/
theorem isFiniteCopower_iff_exists_homEquiv :
    IsFiniteCopower k act ↔ ∃ e : ∀ (V : FGModuleCat.{w} k) (X Y : C),
      ((act.obj V).obj X ⟶ Y) ≃ₗ[k] (V →ₗ[k] (X ⟶ Y)),
      (∀ V X {Y Y'} (f : (act.obj V).obj X ⟶ Y) (g : Y ⟶ Y') v,
        e V X Y' (f ≫ g) v = e V X Y f v ≫ g) ∧
      (∀ V {X X'} Y (g : X ⟶ X') (f : (act.obj V).obj X' ⟶ Y) v,
        e V X Y ((act.obj V).map g ≫ f) v = g ≫ e V X' Y f v) ∧
      ∀ {V V'} X Y (a : V ⟶ V') (f : (act.obj V').obj X ⟶ Y) v,
        e V X Y ((act.map a).app X ≫ f) v = e V' X Y f (a.hom.hom v) := by
  refine ⟨fun h => ?_, fun ⟨e, hY, hX, hV⟩ => ?_⟩
  · obtain ⟨e, hY, hX, hV, -⟩ := h.exists_homEquiv
    exact ⟨e, hY, hX, hV⟩
  have hext : ∀ {V X Y} {f f' : (act.obj V).obj X ⟶ Y},
      (∀ v, e V X Y f v = e V X Y f' v) → f = f' := fun h =>
    (e _ _ _).injective (LinearMap.ext h)
  have hmap : ∀ {V V'} (a : V ⟶ V') X v,
      e V X _ ((act.map a).app X) v = e V' X _ (𝟙 _) (a.hom.hom v) := fun a X v => by
    rw [← hV, Category.comp_id]
  let i : ∀ X, (act.obj (FGModuleCat.of k k)).obj X ⟶ X := fun X =>
    (e _ X X).symm (LinearMap.toSpanSingleton k _ (𝟙 X))
  have hi : ∀ X (v : k), e (FGModuleCat.of k k) X X (i X) v = v • 𝟙 X := fun X v => by
    rw [LinearEquiv.apply_symm_apply]; rfl
  let j : ∀ X, X ⟶ (act.obj (FGModuleCat.of k k)).obj X := fun X =>
    e (FGModuleCat.of k k) X _ (𝟙 _) (1 : k)
  refine isFiniteCopower_of_unitIso (fun X => ⟨⟨fun {V V' a b} => hext fun v => ?_⟩,
    ⟨fun {V V'} a r => hext fun v => ?_⟩⟩) (NatIso.ofComponents (fun X => ⟨i X, j X, ?_, ?_⟩)
      fun {X X'} g => hext fun v => ?_)
  · change e V X _ ((act.map (a + b)).app X) v = e V X _ ((act.map a).app X + (act.map b).app X) v
    rw [map_add, LinearMap.add_apply, hmap, hmap, hmap, ← map_add]
    rfl
  · change e V X _ ((act.map (r • a)).app X) v = e V X _ (r • (act.map a).app X) v
    rw [map_smul, LinearMap.smul_apply, hmap, hmap, ← map_smul]
    rfl
  · refine hext fun v => ?_
    have hv : e (FGModuleCat.of k k) X _ (𝟙 _) v = v • j X := by
      rw [← map_smul, smul_eq_mul, mul_one]
    refine (hY (FGModuleCat.of k k) X (i X) (j X) v).trans ?_
    rw [hi, Linear.smul_comp, Category.id_comp, hv]
  · have h := hY (FGModuleCat.of k k) X (𝟙 _) (i X) (1 : k)
    rw [Category.id_comp, hi, one_smul] at h
    exact h.symm
  · change e _ X X' ((act.obj _).map g ≫ i X') v = e _ X X' (i X ≫ g) v
    rw [hX, hi, hY, hi, Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]

/-- The universal property of a copower: a map out of `V · X` is a linear map from `V` to the maps
out of `X`. -/
theorem nonempty_homEquiv (h : IsFiniteCopower k act) (V : FGModuleCat.{w} k) (X Y : C) :
    Nonempty (((act.obj V).obj X ⟶ Y) ≃ₗ[k] (V →ₗ[k] (X ⟶ Y))) := by
  obtain ⟨e, -⟩ := h.exists_homEquiv
  exact ⟨e V X Y⟩

/-- The graded universal property. Some linear family `ι` of maps from `X` to `V · X` is universal.
When these maps have the degrees of the vectors of a graded space `V`, each linear map of degree `b`
from `V` to the maps out of `X` is composition with exactly one map of degree `b` out of `V · X`. -/
theorem exists_universalFamily (h : IsFiniteCopower k act) (V : FGModuleCat.{w} k) (X : C) :
    ∃ ι : V →ₗ[k] (X ⟶ (act.obj V).obj X),
      (∀ {Y} (φ : V →ₗ[k] (X ⟶ Y)), ∃! f, ∀ v, ι v ≫ f = φ v) ∧
      ∀ [GradedPreadditive C] (deg : ℤ → Submodule k V), DirectSum.IsInternal deg →
        (∀ a, ∀ v ∈ deg a, ι v ∈ homDeg X _ a) →
        ∀ {Y} {b} (φ : V →ₗ[k] (X ⟶ Y)), (∀ a, ∀ v ∈ deg a, φ v ∈ homDeg X Y (a + b)) →
          ∃! f, f ∈ homDeg _ Y b ∧ ∀ v, ι v ≫ f = φ v := by
  obtain ⟨e, hY, -, -, hdeg⟩ := h.exists_homEquiv
  have he : ∀ {Y} (f : (act.obj V).obj X ⟶ Y) v, e V X _ (𝟙 _) v ≫ f = e V X Y f v := fun f v => by
    rw [← hY, Category.id_comp]
  have huniv : ∀ {Y} (φ : V →ₗ[k] (X ⟶ Y)), ∃! f, ∀ v, e V X _ (𝟙 _) v ≫ f = φ v := fun φ =>
    ⟨(e V X _).symm φ, fun v => by rw [he, LinearEquiv.apply_symm_apply], fun f hf =>
      (e V X _).eq_symm_apply.2 (LinearMap.ext fun v => (he f v).symm.trans (hf v))⟩
  refine ⟨e V X _ (𝟙 _), huniv, fun deg hV hι Y b φ hφ => ?_⟩
  obtain ⟨f, hf, huniq⟩ := huniv φ
  refine ⟨f, ⟨(hdeg V deg X hV hι Y b f).2 fun a v hv => ?_, hf⟩, fun f' hf' => huniq f' hf'.2⟩
  rw [← he, hf]
  exact hφ a v hv

/-- The copower by a sum of lines is a sum of shifts. When the universal maps `ι v` from `X` to
`V · X` have degrees `d i` at the vectors of a basis of `V`, then `V · X` is the direct sum of the
shifts of `X` by the integers `d i`, and the inclusions are these maps. -/
theorem exists_shifts (h : IsFiniteCopower k act) (V : FGModuleCat.{w} k) (X : C) :
    ∃ ι : V →ₗ[k] (X ⟶ (act.obj V).obj X), ∀ [GradedPreadditive C] {n : ℕ}
      (v : Module.Basis (Fin n) k V) (d : Fin n → ℤ), (∀ i, ι (v i) ∈ homDeg X _ (d i)) →
      ∃ pr : Fin n → ((act.obj V).obj X ⟶ X), (∀ i, pr i ∈ homDeg _ X (-d i)) ∧
        (∀ i, ι (v i) ≫ pr i = 𝟙 X) ∧ (∀ i j, i ≠ j → ι (v i) ≫ pr j = 0) ∧
        ∑ i, pr i ≫ ι (v i) = 𝟙 _ := by
  obtain ⟨ι, huniv, -⟩ := exists_universalFamily h V X
  refine ⟨ι, fun v d hd => ?_⟩
  choose p hp using fun i => (huniv ((v.coord i).smulRight (𝟙 X))).exists
  choose pr hmem hpr using fun i => exists_part (p i) (-d i)
  have hone : ∀ i, ι (v i) ≫ pr i = 𝟙 X := fun i => by
    have hi : ι (v i) ≫ p i = 𝟙 X := by simp [hp]
    rw [hpr i _ (hd i) (by rw [hi, add_neg_cancel]; exact id_mem X), hi]
  have hzero : ∀ i j, i ≠ j → ι (v i) ≫ pr j = 0 := fun i j hij => by
    have hij : ι (v i) ≫ p j = 0 := by simp [hp, Finsupp.single_eq_of_ne hij.symm]
    rw [hpr j _ (hd i) (by rw [hij]; exact zero_mem _), hij]
  refine ⟨pr, hmem, hone, hzero, (huniv ι).unique ?_ fun u => Category.comp_id _⟩
  have hsum : ∀ i, ι (v i) ≫ ∑ j, pr j ≫ ι (v j) = ι (v i) := fun i => by
    rw [Preadditive.comp_sum, Finset.sum_eq_single i, ← Category.assoc, hone, Category.id_comp]
    · exact fun j _ hj => by rw [← Category.assoc, hzero i j hj.symm, zero_comp]
    · exact fun h => absurd (Finset.mem_univ i) h
  exact LinearMap.congr_fun (v.ext (f₁ := (Linear.rightComp k X _).comp ι) hsum)

/-- The copower is unique up to natural isomorphism. -/
theorem nonempty_iso {act' : FGModuleCat.{w} k ⥤ C ⥤ C} (h : IsFiniteCopower k act)
    (h' : IsFiniteCopower k act') : Nonempty (act ≅ act') := by
  obtain ⟨e, hY, hX, hV, -⟩ := h.exists_homEquiv
  obtain ⟨e', hY', hX', hV', -⟩ := h'.exists_homEquiv
  let i : ∀ V X, (act.obj V).obj X ⟶ (act'.obj V).obj X := fun V X =>
    (e V X _).symm (e' V X _ (𝟙 _))
  let j : ∀ V X, (act'.obj V).obj X ⟶ (act.obj V).obj X := fun V X =>
    (e' V X _).symm (e V X _ (𝟙 _))
  have hi : ∀ V X {Y} (f : (act'.obj V).obj X ⟶ Y) v, e V X Y (i V X ≫ f) v = e' V X Y f v :=
    fun V X Y f v => by rw [hY, LinearEquiv.apply_symm_apply, ← hY', Category.id_comp]
  have hj : ∀ V X {Y} (f : (act.obj V).obj X ⟶ Y) v, e' V X Y (j V X ≫ f) v = e V X Y f v :=
    fun V X Y f v => by rw [hY', LinearEquiv.apply_symm_apply, ← hY, Category.id_comp]
  have hext : ∀ {V X Y} {f f' : (act.obj V).obj X ⟶ Y},
      (∀ v, e V X Y f v = e V X Y f' v) → f = f' := fun h =>
    (e _ _ _).injective (LinearMap.ext h)
  have hext' : ∀ {V X Y} {f f' : (act'.obj V).obj X ⟶ Y},
      (∀ v, e' V X Y f v = e' V X Y f' v) → f = f' := fun h =>
    (e' _ _ _).injective (LinearMap.ext h)
  refine ⟨NatIso.ofComponents (fun V => NatIso.ofComponents (fun X => ⟨i V X, j V X, ?_, ?_⟩)
    fun {X X'} g => ?_) fun {V V'} a => NatTrans.ext (funext fun X => ?_)⟩
  · refine hext fun v => ?_
    rw [hi, ← Category.comp_id (j V X), hj]
  · refine hext' fun v => ?_
    rw [hj, ← Category.comp_id (i V X), hi]
  · refine hext fun v => ?_
    change e V X _ ((act.obj V).map g ≫ i V X') v = e V X _ (i V X ≫ (act'.obj V).map g) v
    rw [hX, hi, ← Category.comp_id (i V X'), hi, ← Category.comp_id ((act'.obj V).map g), hX']
  · refine hext fun v => ?_
    change e V X _ ((act.map a).app X ≫ i V' X) v = e V X _ (i V X ≫ (act'.map a).app X) v
    rw [hV, hi, ← Category.comp_id (i V' X), hi, ← Category.comp_id ((act'.map a).app X), hV']

variable (k C) in
/-- In a linear category with finite direct sums, every object can be tensored with every
finite-dimensional space, functorially in both. -/
theorem exists_isFiniteCopower_of_hasFiniteBiproducts [HasFiniteBiproducts C] :
    ∃ act : FGModuleCat.{w} k ⥤ C ⥤ C, IsFiniteCopower k act :=
  ⟨_, isFiniteCopower_of_unitIso sumOfCopies_flip_linear (sumOfCopiesUnitIso k C)⟩

end General

variable {k : Type w} [Field k]

/-- The tensor product is a copower of finite-dimensional spaces by themselves. -/
theorem isFiniteCopower_tensor :
    IsFiniteCopower k (curriedTensor (FGModuleCat.{w} k)) :=
  isFiniteCopower_of_unitIso (fun X => (⟨inferInstance, inferInstance⟩ :
    (tensorRight X).Additive ∧ (tensorRight X).Linear k)) (leftUnitorNatIso _)

/-- The tensor product with graded spaces is a copower of finite free graded modules over an
algebra. -/
theorem isFiniteCopower_gradedTensor (R : Type v) [CommRing R] [Algebra k R]
    (g : ∀ V : FGModuleCat.{w} k, Fin (Module.finrank k V) → ℤ) :
    IsFiniteCopower k (BasedGradedModule.tensor (R := R) g) :=
  isFiniteCopower_of_unitIso (BasedGradedModule.tensor_flip_linear g)
    (BasedGradedModule.tensorUnitIso g)

/-- Tensoring with the line in degree `n` is a copower, and it is the shift by `n`: it sends a
graded space to one that is isomorphic to it by a map of degree `n`. -/
theorem exists_isFiniteCopower_shift (n : ℤ) :
    ∃ act : FGModuleCat.{w} k ⥤ BasedGradedModule k ⥤ BasedGradedModule k, IsFiniteCopower k act ∧
      ∀ X, ∃ i : X ≅ (act.obj (FGModuleCat.of k k)).obj X, i.hom ∈ homDeg X _ n := by
  refine ⟨_, isFiniteCopower_gradedTensor k fun _ _ => n, fun X => ?_⟩
  obtain ⟨inc, pr, hinc, -, hone, -, hsum⟩ :=
    BasedGradedModule.exists_shifts (fun _ _ => n) (FGModuleCat.of k k) X
  have := BasedGradedModule.uniqueLine k
  exact ⟨⟨inc default, pr default, hone _, (Fintype.sum_unique _).symm.trans hsum⟩, hinc _⟩

/-- Tensoring with the line in degree one is a copower of rational graded spaces. -/
theorem isFiniteCopower_shift :
    IsFiniteCopower ℚ (BasedGradedModule.tensor (R := ℚ) fun _ _ => 1) :=
  isFiniteCopower_gradedTensor ℚ _

/-- A copower exists: on finite-dimensional spaces themselves. -/
theorem exists_isFiniteCopower :
    ∃ act : FGModuleCat.{0} ℂ ⥤ FGModuleCat.{0} ℂ ⥤ FGModuleCat.{0} ℂ, IsFiniteCopower ℂ act :=
  ⟨_, isFiniteCopower_tensor⟩

/-- Tensoring after conjugation is no copower: it is only semilinear in the space. -/
theorem not_isFiniteCopower_conjugateTensor : ¬ IsFiniteCopower ℂ conjugateTensor := fun h =>
  not_linear_conjugateTensor (h.linear_left _).2

/-- Tensoring complex spaces with real ones, and then conjugating the entries of all matrices, is no
copower. It changes no object, but at the line it is not naturally the identity. -/
theorem not_isFiniteCopower_twistedTensor :
    ¬ IsFiniteCopower ℝ
      (BasedGradedModule.twistedTensor (R := ℂ) (fun _ _ => 0) Complex.conjAe.toAlgHom) := by
  intro h
  obtain ⟨ψ⟩ := h.nonempty_unitIso
  let X : BasedGradedModule ℂ := ⟨Unit, fun _ => 0⟩
  let e : _ ≅ X := ψ.app X
  have he : _ ≫ e.hom = e.hom ≫ (Complex.I • 𝟙 X) := ψ.hom.naturality _
  have hI : Complex.conjAe.toAlgHom Complex.I - Complex.I ≠ 0 := fun h => by
    have : (-1 : ℝ) - 1 = 0 := congrArg Complex.im h
    norm_num at this
  rw [BasedGradedModule.twistedTensor_map_smul_id, Linear.smul_comp, Category.id_comp,
    Linear.comp_smul, Category.comp_id, ← sub_eq_zero, ← sub_smul] at he
  have hid : 𝟙 X = 0 := by
    rw [← e.inv_hom_id, (smul_eq_zero_iff_right hI).1 he, comp_zero]
  exact one_ne_zero (α := ℂ) (congrFun₂ hid () ())

/-- Forgetting the space is no copower: it is not additive in the space. -/
theorem not_isFiniteCopower_const :
    ¬ IsFiniteCopower k ((Functor.const (FGModuleCat.{w} k)).obj (𝟭 (FGModuleCat.{w} k))) := by
  intro h
  have := (h.linear_left (FGModuleCat.of k k)).1
  have h0 := (((Functor.const (FGModuleCat.{w} k)).obj (𝟭 (FGModuleCat.{w} k))).flip.obj
    (FGModuleCat.of k k)).map_zero (FGModuleCat.of k k) (FGModuleCat.of k k)
  exact one_ne_zero (α := k)
    (congrArg (fun f : FGModuleCat.of k k ⟶ FGModuleCat.of k k => f.hom.hom 1) h0)

/-- Zero is no copower: it is not the identity at the line. -/
theorem not_isFiniteCopower_zero :
    ¬ IsFiniteCopower k ((Functor.const (FGModuleCat.{w} k)).obj
      ((Functor.const (FGModuleCat.{w} k)).obj (FGModuleCat.of k (Fin 0 → k)))) := by
  intro h
  obtain ⟨ψ⟩ := h.nonempty_unitIso
  have e := (ψ.app (FGModuleCat.of k k))
  have : (𝟙 (FGModuleCat.of k k)) = 0 := by
    calc 𝟙 _ = e.inv ≫ 𝟙 _ ≫ e.hom := by rw [Category.id_comp, e.inv_hom_id]
      _ = e.inv ≫ (0 : _ ⟶ _) ≫ e.hom := by
          congr 2
          apply FGModuleCat.hom_ext
          ext x
          exact Subsingleton.elim (α := Fin 0 → k) _ _
      _ = 0 := by rw [Limits.zero_comp, Limits.comp_zero]
  exact one_ne_zero (α := k)
    (congrArg (fun f : FGModuleCat.of k k ⟶ FGModuleCat.of k k => f.hom.hom 1) this)

end TensorCat.FiniteCopowerTest
