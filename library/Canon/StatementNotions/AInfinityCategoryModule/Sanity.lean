import Canon.Lemmas.StatementNotions.AInfinityCategory.Enriched
import Canon.Lemmas.StatementNotions.AInfinityCategory.Existence
import Canon.Lemmas.StatementNotions.OneBall.Points
import Canon.Models.StatementNotions.PathCategory
import Canon.StatementNotions.AInfinityCategoryModule
import Canon.Lemmas.StatementNotions.OneBall.Maps

/-!
# Tests for modules over disk-like A∞ `1`-categories

* The complexes of morphisms from, or to, an object form a right, or left, module; so do
  differential graded modules, and the chains on the paths that start, or end, in a subspace.
* Homeomorphisms act by maps homotopic to the identity.  So the free modules on the points of
  intervals are no module.
* Up to homotopy, the action on the values at the unit interval is associative and product morphisms
  act as the identity.
* Over a differential graded category, the modules whose complexes do not depend on the interval are
  differential graded modules.
-/

noncomputable section

namespace PLBlob.AInfinityCategoryModuleSanity

open CategoryTheory MonoidalCategory AInfinityCategory Set

universe w v u

variable {K : Type w} [CommRing K]

section Examples

variable {Obj : Type} {hom : Obj → Obj → OneBall ⥤ ChainComplex (ModuleCat.{w} K) ℕ}
  (A : AInfinityCategory hom)

/-- The morphisms out of an object form a right module. -/
theorem exists_rightModule_hom (x : Obj) : ∃ R : A.RightModule (hom x), R.act = A.comp x :=
  A.exists_rightModule_of_homotopy _ (A.comp_natural x) (A.comp_assoc x) fun y b hb hb' f => by
    have h := A.nonempty_homotopy x y le_rfl hb hb' f
    rwa [GluingMap.padBelow_self, Category.comp_id] at h

/-- The morphisms to an object form a left module. -/
theorem exists_leftModule_hom (z : Obj) :
    ∃ L : A.LeftModule fun x => hom x z, L.act = fun x y => A.comp x y z :=
  A.exists_leftModule_of_homotopy _ (fun x y => A.comp_natural x y z)
    (fun x y t => A.comp_assoc x y t z) fun x a ha ha' f => by
      have h := A.nonempty_homotopy x z ha ha' le_rfl f
      rwa [GluingMap.padAbove_self, Category.id_comp] at h

/-- The category of paths of a space acts by gluing.  The chains on the maps from intervals to the
space whose first end lies in a given subset form a right module over it, those on the maps whose
last end lies there a left module. -/
theorem exists_modules_of_paths (K T : Type) [CommRing K] [TopologicalSpace T] :
    ∃ A : AInfinityCategory fun x y : T => PathCategory.chains K {x} {y},
      A.comp = (fun x y z => PathCategory.comp K {x} y {z}) ∧
        A.product = PathCategory.product K ∧ ∀ P : Set T,
          (∃ R : A.RightModule fun x => PathCategory.chains K P {x},
            R.act = fun x y => PathCategory.comp K P x {y}) ∧
          ∃ L : A.LeftModule fun x => PathCategory.chains K {x} P,
            L.act = fun x y => PathCategory.comp K {x} y P := by
  obtain ⟨A, hA, hA'⟩ := PathCategory.exists_category T K
  exact ⟨A, hA, hA', fun P =>
    ⟨PathCategory.exists_rightModule hA hA' P, PathCategory.exists_leftModule hA hA' P⟩⟩

section Enriched

variable {C : Type} [EnrichedCategory (ChainComplex (ModuleCat.{w} K) ℕ) C]
  {A : AInfinityCategory fun x y : C => (Functor.const OneBall).obj
    (x ⟶[ChainComplex (ModuleCat.{w} K) ℕ] y)}
  (hA : A.comp = fun x y z _ _ _ _ _ => eComp (ChainComplex (ModuleCat.{w} K) ℕ) x y z)
  (hA' : A.product = fun x _ => eId (ChainComplex (ModuleCat.{w} K) ℕ) x)
  (M : C → ChainComplex (ModuleCat.{w} K) ℕ)

include hA hA'

/-- A differential graded right module is a right module. -/
theorem exists_rightModule_of_enriched
    (act : ∀ x y, M x ⊗ (x ⟶[ChainComplex (ModuleCat.{w} K) ℕ] y) ⟶ M y)
    (hassoc : ∀ x y z, act x y ▷ _ ≫ act y z = (α_ _ _ _).hom ≫
      _ ◁ eComp (ChainComplex (ModuleCat.{w} K) ℕ) x y z ≫ act x z)
    (hunit : ∀ x, (ρ_ _).inv ≫ _ ◁ eId (ChainComplex (ModuleCat.{w} K) ℕ) x ≫ act x x = 𝟙 _) :
    ∃ R : A.RightModule fun x => (Functor.const OneBall).obj (M x),
      R.act = fun x y _ _ _ _ _ => act x y := by
  refine A.exists_rightModule_of_homotopy _ (fun x y => GluingMap.isNatural_const (act x y))
    (fun x y z _ _ _ _ _ _ _ => ?_) fun x b hb hb' f => ?_
  · rw [hA]
    exact hassoc x y z
  · rw [hA']
    exact ⟨.ofEq ((Category.id_comp _).trans (GluingMap.padAbove_const (hunit x) hb hb'))⟩

/-- A differential graded left module is a left module. -/
theorem exists_leftModule_of_enriched
    (act : ∀ x y, (x ⟶[ChainComplex (ModuleCat.{w} K) ℕ] y) ⊗ M y ⟶ M x)
    (hassoc : ∀ x y z, eComp (ChainComplex (ModuleCat.{w} K) ℕ) x y z ▷ _ ≫ act x z =
      (α_ _ _ _).hom ≫ _ ◁ act y z ≫ act x y)
    (hunit : ∀ x, (λ_ _).inv ≫ eId (ChainComplex (ModuleCat.{w} K) ℕ) x ▷ _ ≫ act x x = 𝟙 _) :
    ∃ L : A.LeftModule fun x => (Functor.const OneBall).obj (M x),
      L.act = fun x y _ _ _ _ _ => act x y := by
  refine A.exists_leftModule_of_homotopy _ (fun x y => GluingMap.isNatural_const (act x y))
    (fun x y z _ _ _ _ _ _ _ => ?_) fun x a ha ha' f => ?_
  · rw [hA]
    exact hassoc x y z
  · rw [hA']
    exact ⟨.ofEq ((Category.id_comp _).trans (GluingMap.padBelow_const (hunit x) ha ha'))⟩

end Enriched

end Examples

section Properties

variable {Obj : Type} {hom : Obj → Obj → OneBall ⥤ ChainComplex (ModuleCat.{w} K) ℕ}
  {A : AInfinityCategory hom} {M : Obj → OneBall ⥤ ChainComplex (ModuleCat.{w} K) ℕ}

/-- Homeomorphisms of the unit interval act on right modules by maps homotopic to the identity. -/
theorem nonempty_homotopy_right (R : A.RightModule M) (x : Obj) (f : OneBall.unit ⟶ .unit) :
    Nonempty (Homotopy ((M x).map f) (𝟙 _)) := by
  have h := R.nonempty_homotopy x zero_lt_one le_rfl f
  rwa [GluingMap.padAbove_self, Category.comp_id] at h

/-- Homeomorphisms of the unit interval act on left modules by maps homotopic to the identity. -/
theorem nonempty_homotopy_left (L : A.LeftModule M) (x : Obj) (f : OneBall.unit ⟶ .unit) :
    Nonempty (Homotopy ((M x).map f) (𝟙 _)) := by
  have h := L.nonempty_homotopy x le_rfl zero_lt_one f
  rwa [GluingMap.padBelow_self, Category.comp_id] at h

/-- The free modules on the points of intervals are no right module. -/
theorem isEmpty_rightModule_points [Nontrivial K] [Nonempty Obj] :
    IsEmpty (A.RightModule fun _ => OneBall.points K) := ⟨fun R =>
  have ⟨f, hf⟩ := OneBall.exists_isEmpty_homotopy_points K
  have ⟨h⟩ := nonempty_homotopy_right R (Classical.arbitrary Obj) f
  hf.false h⟩

/-- The free modules on the points of intervals are no left module. -/
theorem isEmpty_leftModule_points [Nontrivial K] [Nonempty Obj] :
    IsEmpty (A.LeftModule fun _ => OneBall.points K) := ⟨fun L =>
  have ⟨f, hf⟩ := OneBall.exists_isEmpty_homotopy_points K
  have ⟨h⟩ := nonempty_homotopy_left L (Classical.arbitrary Obj) f
  hf.false h⟩

/-- Up to homotopy, product morphisms act on a right module as the identity. -/
theorem nonempty_homotopy_act_product (R : A.RightModule M) (x : Obj) {t : ℝ} (h : 0 < t)
    (h' : t < 1) (f : OneBall.unit ⟶ .mk h) :
    Nonempty (Homotopy ((ρ_ _).inv ≫ ((M x).map f ⊗ₘ A.product x _) ≫ R.act x x h h') (𝟙 _)) := by
  have := R.nonempty_homotopy x h h'.le f
  rwa [GluingMap.padAbove, dif_pos h', rightUnitor_inv_naturality_assoc,
    ← tensorHom_def_assoc] at this

/-- Up to homotopy, product morphisms act on a left module as the identity. -/
theorem nonempty_homotopy_product_act (L : A.LeftModule M) (x : Obj) {t : ℝ} (h : 0 < t)
    (h' : t < 1) (f : OneBall.unit ⟶ .mk h') :
    Nonempty (Homotopy ((λ_ _).inv ≫ (A.product x _ ⊗ₘ (M x).map f) ≫ L.act x x h h') (𝟙 _)) := by
  have := L.nonempty_homotopy x h.le h' f
  rwa [GluingMap.padBelow, dif_pos h, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
    ← tensorHom_def_assoc] at this

/-- Up to homotopy, the action on the values of a right module at the unit interval, along
homeomorphisms to its halves, is associative. -/
theorem exists_homotopy_right_assoc (R : A.RightModule M) :
    ∃ (e : OneBall.unit ⟶ .mk one_half_pos) (e' : OneBall.unit ⟶ .mk one_half_lt_one),
      ∀ x y z : Obj, Nonempty (Homotopy
        ((((M x).map e ⊗ₘ (hom x y).map e') ≫ R.act x y _ _) ▷ _ ≫
          ((M y).map e ⊗ₘ (hom y z).map e') ≫ R.act y z _ _)
        ((α_ _ _ _).hom ≫ _ ◁ (((hom x y).map e ⊗ₘ (hom y z).map e') ≫ A.comp x y z _ _) ≫
          ((M x).map e ⊗ₘ (hom x z).map e') ≫ R.act x z _ _)) := by
  obtain ⟨e, e', k, H⟩ := GluingMap.exists_reassociation
  refine ⟨e, e', fun x y z => ?_⟩
  obtain ⟨h⟩ := nonempty_homotopy_right R z k
  exact ⟨(Homotopy.ofEq (Category.comp_id _).symm).trans ((h.compLeft _).symm.trans (Homotopy.ofEq
    (H (R.act_natural x y) (R.act_natural y z) (A.comp_natural x y z) (R.act_assoc x y z))))⟩

/-- Up to homotopy, the action on the values of a left module at the unit interval, along
homeomorphisms to its halves, is associative. -/
theorem exists_homotopy_left_assoc (L : A.LeftModule M) :
    ∃ (e : OneBall.unit ⟶ .mk one_half_pos) (e' : OneBall.unit ⟶ .mk one_half_lt_one),
      ∀ x y z : Obj, Nonempty (Homotopy
        ((((hom x y).map e ⊗ₘ (hom y z).map e') ≫ A.comp x y z _ _) ▷ _ ≫
          ((hom x z).map e ⊗ₘ (M z).map e') ≫ L.act x z _ _)
        ((α_ _ _ _).hom ≫ _ ◁ (((hom y z).map e ⊗ₘ (M z).map e') ≫ L.act y z _ _) ≫
          ((hom x y).map e ⊗ₘ (M y).map e') ≫ L.act x y _ _)) := by
  obtain ⟨e, e', k, H⟩ := GluingMap.exists_reassociation
  refine ⟨e, e', fun x y z => ?_⟩
  obtain ⟨h⟩ := nonempty_homotopy_left L x k
  exact ⟨(Homotopy.ofEq (Category.comp_id _).symm).trans ((h.compLeft _).symm.trans (Homotopy.ofEq
    (H (A.comp_natural x y z) (L.act_natural x z) (L.act_natural y z) (L.act_assoc x y z))))⟩

end Properties

section Constant

/-- There is a homeomorphism of two intervals that carries a given inner point to a given inner
point. -/
theorem exists_hom_apply_eq {a b c a' b' c' : ℝ} (hab : a < b) (hbc : b < c) (hab' : a' < b')
    (hbc' : b' < c') : ∃ h : OneBall.mk (hab.trans hbc) ⟶ .mk (hab'.trans hbc'),
      (h.1 ⟨b, hab.le, hbc.le⟩ : ℝ) = b' := by
  let s := (b' - a') / (b - a)
  let t := (c' - b') / (c - b)
  have hs : 0 < s := div_pos (sub_pos.2 hab') (sub_pos.2 hab)
  have ht : 0 < t := div_pos (sub_pos.2 hbc') (sub_pos.2 hbc)
  have hs' : s * (a - b) = a' - b' := by
    linarith [div_mul_cancel₀ (b' - a') (sub_pos.2 hab).ne']
  have ht' : t * (c - b) = c' - b' := div_mul_cancel₀ _ (sub_pos.2 hbc).ne'
  let p (r : ℝ) (x : Icc a c) : (univ : Set ℝ) := ⟨r * (x - b) + b', mem_univ _⟩
  have hp (r : ℝ) : IsPL (p r) :=
    isPL_of_affine (by fun_prop) (r • (AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ b) +
      AffineMap.const ℝ ℝ b') fun x => by simp [p]
  let f (x : ℝ) : ℝ := min (s * (x - b)) 0 + max (t * (x - b)) 0 + b'
  have hf (x : ℝ) : x ≤ b ∧ f x = s * (x - b) + b' ∨ b ≤ x ∧ f x = t * (x - b) + b' := by
    obtain h | h := le_total x b
    · exact .inl ⟨h, by simp [f, min_eq_left (mul_nonpos_of_nonneg_of_nonpos hs.le (sub_nonpos.2 h)),
        max_eq_right (mul_nonpos_of_nonneg_of_nonpos ht.le (sub_nonpos.2 h))]⟩
    · exact .inr ⟨h, by simp [f, min_eq_right (mul_nonneg hs.le (sub_nonneg.2 h)),
        max_eq_left (mul_nonneg ht.le (sub_nonneg.2 h))]⟩
  have hm : StrictMono f := fun x y hxy => by
    obtain ⟨h, e⟩ | ⟨h, e⟩ := hf x <;> obtain ⟨h', e'⟩ | ⟨h', e'⟩ := hf y <;> rw [e, e']
    · nlinarith
    · obtain rfl | h := h.eq_or_lt
      · nlinarith
      · nlinarith [mul_pos hs (sub_pos.2 h), mul_nonneg ht.le (sub_nonneg.2 h')]
    · linarith
    · nlinarith
  have ha : f a = a' := by
    obtain ⟨h, e⟩ | ⟨h, e⟩ := hf a <;> linarith
  have hc : f c = c' := by
    obtain ⟨h, e⟩ | ⟨h, e⟩ := hf c <;> linarith
  obtain ⟨h, hh⟩ := OneBall.exists_hom (hab.trans hbc) (hab'.trans hbc')
    (fun x => ⟨f x, ha.symm.trans_le (hm.monotone x.2.1), (hm.monotone x.2.2).trans_eq hc⟩)
    (.of_eq_or (hp s) (hp t) (by fun_prop) fun x => (hf x).imp And.right And.right)
    (fun _ _ h => hm h) ha hc
  exact ⟨h, (congrArg Subtype.val (hh _)).trans (by simp [f])⟩

/-- Natural gluing maps on constant functors do not depend on the intervals. -/
theorem eq_of_isNatural_const {C : Type u} [Category.{v} C] [MonoidalCategory C] {F G H : C}
    {m : GluingMap ((Functor.const OneBall).obj F) ((Functor.const OneBall).obj G)
      ((Functor.const OneBall).obj H)} (hm : m.IsNatural) {a b c a' b' c' : ℝ} (hab : a < b)
    (hbc : b < c) (hab' : a' < b') (hbc' : b' < c') : m hab hbc = m hab' hbc' := by
  obtain ⟨h, hh⟩ := exists_hom_apply_eq hab hbc hab' hbc'
  obtain ⟨f, g, hf, hg⟩ := OneBall.exists_restrict hab hbc hab' hbc' h hh
  have e := hm hab hbc hab' hbc' f g h hf hg
  exact (Category.comp_id _).symm.trans (e.trans (by simp))

variable {C : Type} [EnrichedCategory (ChainComplex (ModuleCat.{w} K) ℕ) C]
  {A : AInfinityCategory fun x y : C => (Functor.const OneBall).obj
    (x ⟶[ChainComplex (ModuleCat.{w} K) ℕ] y)}
  (hA : A.comp = fun x y z _ _ _ _ _ => eComp (ChainComplex (ModuleCat.{w} K) ℕ) x y z)
  (hA' : A.product = fun x _ => eId (ChainComplex (ModuleCat.{w} K) ℕ) x)
  {M : C → ChainComplex (ModuleCat.{w} K) ℕ}

include hA hA'

/-- Conversely, a right module over a differential graded category whose complexes do not depend on
the interval is a differential graded right module, unital up to homotopy: the action does not
depend on the intervals. -/
theorem exists_enriched_of_rightModule
    (R : A.RightModule fun x => (Functor.const OneBall).obj (M x)) :
    ∃ act : ∀ x y, M x ⊗ (x ⟶[ChainComplex (ModuleCat.{w} K) ℕ] y) ⟶ M y,
      (R.act = fun x y _ _ _ _ _ => act x y) ∧
        (∀ x y z, act x y ▷ _ ≫ act y z = (α_ _ _ _).hom ≫
          _ ◁ eComp (ChainComplex (ModuleCat.{w} K) ℕ) x y z ≫ act x z) ∧
        ∀ x, Nonempty (Homotopy
          ((ρ_ _).inv ≫ _ ◁ eId (ChainComplex (ModuleCat.{w} K) ℕ) x ≫ act x x) (𝟙 _)) := by
  have h : R.act = fun x y _ _ _ _ _ => R.act x y zero_lt_one one_lt_two := by
    funext x y a b c hab hbc
    exact eq_of_isNatural_const (R.act_natural x y) _ _ _ _
  refine ⟨_, h, fun x y z => ?_, fun x => ?_⟩
  · have e := R.act_assoc x y z zero_lt_one one_lt_two (show (2 : ℝ) < 3 by norm_num)
    rw [h, hA] at e
    exact e
  · obtain ⟨f, -⟩ := OneBall.exists_lowerHalf
    have e := nonempty_homotopy_act_product R x one_half_pos one_half_lt_one f
    rw [h, hA'] at e
    exact e.map fun e => (Homotopy.ofEq (by
      rw [← id_tensorHom]
      rfl)).trans e

/-- Conversely, a left module over a differential graded category whose complexes do not depend on
the interval is a differential graded left module, unital up to homotopy: the action does not
depend on the intervals. -/
theorem exists_enriched_of_leftModule
    (L : A.LeftModule fun x => (Functor.const OneBall).obj (M x)) :
    ∃ act : ∀ x y, (x ⟶[ChainComplex (ModuleCat.{w} K) ℕ] y) ⊗ M y ⟶ M x,
      (L.act = fun x y _ _ _ _ _ => act x y) ∧
        (∀ x y z, eComp (ChainComplex (ModuleCat.{w} K) ℕ) x y z ▷ _ ≫ act x z =
          (α_ _ _ _).hom ≫ _ ◁ act y z ≫ act x y) ∧
        ∀ x, Nonempty (Homotopy
          ((λ_ _).inv ≫ eId (ChainComplex (ModuleCat.{w} K) ℕ) x ▷ _ ≫ act x x) (𝟙 _)) := by
  have h : L.act = fun x y _ _ _ _ _ => L.act x y zero_lt_one one_lt_two := by
    funext x y a b c hab hbc
    exact eq_of_isNatural_const (L.act_natural x y) _ _ _ _
  refine ⟨_, h, fun x y z => ?_, fun x => ?_⟩
  · have e := L.act_assoc x y z zero_lt_one one_lt_two (show (2 : ℝ) < 3 by norm_num)
    rw [h, hA] at e
    exact e
  · obtain ⟨f, -⟩ := OneBall.exists_upperHalf
    have e := nonempty_homotopy_product_act L x one_half_pos one_half_lt_one f
    rw [h, hA'] at e
    exact e.map fun e => (Homotopy.ofEq (by
      rw [← tensorHom_id]
      rfl)).trans e

end Constant

end PLBlob.AInfinityCategoryModuleSanity

end
