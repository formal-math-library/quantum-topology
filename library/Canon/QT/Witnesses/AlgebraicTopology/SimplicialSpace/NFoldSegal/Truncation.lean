import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal.Truncation


open CategoryTheory Limits Opposite Simplicial SimplexCategory
open CategoryTheory.NFoldSimplicialObject

namespace QT.Witnesses.AlgebraicTopology.SimplicialSpace.NFoldSegal.Truncation

def chainSub (n : ℕ) : AddSubmonoid (Fin (n + 1) → ℤ) where
  carrier := {g | Monotone g}
  add_mem' ha hb := Monotone.add ha hb
  zero_mem' := monotone_const

def chainMap {n m : ℕ} (θ : Fin (n + 1) →o Fin (m + 1)) : chainSub m →+ chainSub n where
  toFun g := ⟨g.1 ∘ θ, g.2.comp θ.monotone⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def chainMon : SimplexCategoryᵒᵖ ⥤ MonCat.{0} where
  obj b := MonCat.of (Multiplicative (chainSub b.unop.len))
  map θ := MonCat.ofHom (AddMonoidHom.toMultiplicative (chainMap θ.unop.toOrderHom))
  map_id _ := rfl
  map_comp _ _ := rfl

noncomputable def barZ : NFoldSimplicialObject 2 DeltaGenerated.{0} :=
  Functor.prod' (Pi.eval (fun _ => SimplexCategoryᵒᵖ) 1)
      (Pi.eval (fun _ => SimplexCategoryᵒᵖ) 0) ⋙
    Functor.uncurry.obj (chainMon ⋙ MonCat.toCat ⋙ nerveFunctor) ⋙
    TopCat.discrete ⋙ TopCat.toDeltaGenerated

abbrev Pt : Type := barZ.obj fun _ => op ⦋0⦌

noncomputable abbrev Hs (x y : Pt) : SimplicialObject TopCat.{0} :=
  Functor.pi' (fun _ => 𝟭 _) ⋙ homObject barZ x y ⋙ DeltaGenerated.deltaGeneratedToTop

def val {x y : Pt} (p : homSpace barZ x y fun _ => op ⦋0⦌) : ℤ :=
  (Multiplicative.toAdd p.1.2.1.hom).1 0

def chain {x y : Pt} (p : homSpace barZ x y fun _ => op ⦋1⦌) : Fin 2 → ℤ :=
  (Multiplicative.toAdd p.1.2.1.hom).1

abbrev BC (n : ℕ) : Type := SingleObj (Multiplicative (chainSub n))

theorem sub0 (k : Fin 1 → SimplexCategoryᵒᵖ) : Subsingleton ((level barZ 0).obj k) :=
  ⟨fun _ _ => ComposableArrows.ext₀ rfl⟩

theorem subPt : Subsingleton Pt := ⟨fun _ _ => ComposableArrows.ext₀ rfl⟩

theorem mono2 {m n : ℤ} (h : m ≤ n) : Monotone ![m, n] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

theorem mono3 {m n l : ℤ} (h : m ≤ n) (h' : n ≤ l) : Monotone ![m, n, l] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [Fin.le_def]; omega

variable {x y : Pt}

noncomputable section

def arr {n : ℕ} (c : chainSub n) : ComposableArrows (BC n) 1 :=
  ComposableArrows.mk₁ (X₀ := SingleObj.star _) (X₁ := SingleObj.star _) (Multiplicative.ofAdd c)

def pt0 (x y : Pt) (m : ℤ) : homSpace barZ x y fun _ => op ⦋0⦌ :=
  ⟨(ContinuousMap.const _ (degen barZ x _),
    arr (n := 0) ⟨fun _ => m, monotone_const⟩,
    ContinuousMap.const _ (degen barZ y _)),
    rfl, (sub0 fun _ => op ⦋0⦌).elim _ _, (sub0 fun _ => op ⦋0⦌).elim _ _, rfl⟩

def pt1 (x y : Pt) (m n : ℤ) (h : m ≤ n) : homSpace barZ x y fun _ => op ⦋1⦌ :=
  ⟨(ContinuousMap.const _ (degen barZ x _),
    arr (n := 1) ⟨![m, n], mono2 h⟩,
    ContinuousMap.const _ (degen barZ y _)),
    rfl, (sub0 fun _ => op ⦋1⦌).elim _ _, (sub0 fun _ => op ⦋1⦌).elim _ _, rfl⟩

def pt2 (x y : Pt) (m n l : ℤ) (h : m ≤ n) (h' : n ≤ l) :
    homSpace barZ x y fun _ => op ⦋2⦌ :=
  ⟨(ContinuousMap.const _ (degen barZ x _),
    arr (n := 2) ⟨![m, n, l], mono3 h h'⟩,
    ContinuousMap.const _ (degen barZ y _)),
    rfl, (sub0 fun _ => op ⦋2⦌).elim _ _, (sub0 fun _ => op ⦋2⦌).elim _ _, rfl⟩

theorem arr_ext {M : Type} [Monoid M] {F G : ComposableArrows (SingleObj M) 1}
    (h : F.hom = G.hom) : F = G :=
  ComposableArrows.ext₁ rfl rfl (by simpa using h)

theorem ext0 {p q : homSpace barZ x y fun _ => op ⦋0⦌} (h : val p = val q) : p = q := by
  refine Subtype.ext (Prod.ext (ContinuousMap.ext fun _ => (sub0 _).elim _ _)
    (Prod.ext (arr_ext ?_) (ContinuousMap.ext fun _ => (sub0 _).elim _ _)))
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  funext i
  rw [Fin.fin_one_eq_zero i]
  exact h

theorem ext1 {p q : homSpace barZ x y fun _ => op ⦋1⦌} (h : chain p = chain q) : p = q := by
  refine Subtype.ext (Prod.ext (ContinuousMap.ext fun _ => (sub0 _).elim _ _)
    (Prod.ext (arr_ext ?_) (ContinuousMap.ext fun _ => (sub0 _).elim _ _)))
  exact Multiplicative.toAdd.injective (Subtype.ext h)

theorem continuous_of_DG {Y : TopCat.{0}} {Z : Type} [TopologicalSpace Z] {g : Y → Z}
    (hg : Continuous g) :
    Continuous
      (fun y : (DeltaGenerated.deltaGeneratedToTop.obj (TopCat.toDeltaGenerated.obj Y)) => g y) :=
  hg.comp (GeneratedByTopCat.adjCounit.app Y).hom.continuous

theorem val_continuous (x y : Pt) : Continuous (fun p : (Hs x y) _⦋0⦌ => val p) := by
  refine continuous_of_DG (Y := TopCat.of (homSpace barZ x y fun _ => op ⦋0⦌)) (g := val) ?_
  have h1 : Continuous (fun e : (level barZ 1).obj (fun _ => op ⦋0⦌) =>
      (Multiplicative.toAdd (e : ComposableArrows (BC 0) 1).hom).1 0) :=
    continuous_of_DG (Y := TopCat.discrete.obj (ComposableArrows (BC 0) 1))
      continuous_of_discreteTopology
  exact h1.comp (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))

theorem val_path (f : C(unitInterval, (Hs x y) _⦋0⦌)) (s t : unitInterval) :
    val (f s) = val (f t) :=
  PreconnectedSpace.constant inferInstance ((val_continuous x y).comp f.continuous)

def cls {p q : (Hs x y) _⦋0⦌} (e : (Hs x y) _⦋1⦌)
    (h : ((Hs x y).δ 1 e, (Hs x y).δ 0 e) = (p, q)) :
    ZerothHomotopy ((Hs x y).MappingSpace p q) :=
  ZerothHomotopy.mk (ContinuousMap.toHomotopyPullback _ _ ⟨(e, PUnit.unit), h⟩)

theorem cls_congr {p q : (Hs x y) _⦋0⦌} {e e' : (Hs x y) _⦋1⦌} (he : e = e')
    (h : ((Hs x y).δ 1 e, (Hs x y).δ 0 e) = (p, q))
    (h' : ((Hs x y).δ 1 e', (Hs x y).δ 0 e') = (p, q)) : cls e h = cls e' h' := by
  subst he
  rfl

theorem bd1 (m n : ℤ) (h : m ≤ n) :
    ((Hs x y).δ 1 (pt1 x y m n h), (Hs x y).δ 0 (pt1 x y m n h)) = (pt0 x y m, pt0 x y n) :=
  Prod.ext (ext0 rfl) (ext0 rfl)

def cls1 (m n : ℤ) (h : m ≤ n) :
    ZerothHomotopy ((Hs x y).MappingSpace (pt0 x y m) (pt0 x y n)) :=
  cls (pt1 x y m n h) (bd1 m n h)

theorem sigma0_pt0 (m : ℤ) : (Hs x y).σ 0 (pt0 x y m) = pt1 x y m m le_rfl :=
  ext1 (funext fun i => by fin_cases i <;> rfl)

theorem delta2_pt2 (m n l : ℤ) (h : m ≤ n) (h' : n ≤ l) :
    (Hs x y).δ 2 (pt2 x y m n l h h') = pt1 x y m n h :=
  ext1 (funext fun i => by fin_cases i <;> rfl)

theorem delta0_pt2 (m n l : ℤ) (h : m ≤ n) (h' : n ≤ l) :
    (Hs x y).δ 0 (pt2 x y m n l h h') = pt1 x y n l h' :=
  ext1 (funext fun i => by fin_cases i <;> rfl)

theorem delta1_pt2 (m n l : ℤ) (h : m ≤ n) (h' : n ≤ l) :
    (Hs x y).δ 1 (pt2 x y m n l h h') = pt1 x y m l (h.trans h') :=
  ext1 (funext fun i => by fin_cases i <;> rfl)

def mpt (m n : ℤ) (h : m ≤ n) : (Hs x y).MappingSpace (pt0 x y m) (pt0 x y n) :=
  ContinuousMap.toHomotopyPullback _ _ ⟨(pt1 x y m n h, PUnit.unit), bd1 m n h⟩

theorem mpt_path (m n : ℤ) (h : m ≤ n) (t : unitInterval) :
    (mpt (x := x) (y := y) m n h).1.1 t = (pt0 x y m, pt0 x y n) :=
  bd1 m n h

theorem composes_pt (m n l : ℤ) (h : m ≤ n) (h' : n ≤ l) :
    (Hs x y).Composes (cls1 m n h) (cls1 n l h') (cls1 m l (h.trans h')) := by
  refine ⟨pt2 x y m n l h h', mpt m n h, mpt n l h', mpt m l (h.trans h'),
    (delta2_pt2 _ _ _ _ _).symm, (delta0_pt2 _ _ _ _ _).symm, (delta1_pt2 _ _ _ _ _).symm,
    fun t => ?_, rfl, rfl, rfl⟩
  rw [mpt_path, mpt_path, mpt_path]
  exact ⟨rfl, rfl, rfl⟩

theorem le_of_cls {p q : (Hs x y) _⦋0⦌} (a : ZerothHomotopy ((Hs x y).MappingSpace p q)) :
    val p ≤ val q := by
  obtain ⟨⟨⟨f, e, u⟩, h0, h1⟩, rfl⟩ := ZerothHomotopy.mk_surjective a
  have hs := val_path (ContinuousMap.fst.comp f) 0 1
  have ht := val_path (ContinuousMap.snd.comp f) 0 1
  have e0 : val p = val (f 1).1 := by rw [h1]; rfl
  have e1 : val q = val (f 1).2 := by rw [h1]; rfl
  have e2 : val (f 0).1 = chain e 0 := by rw [h0]; rfl
  have e3 : val (f 0).2 = chain e 1 := by rw [h0]; rfl
  have hm : chain e 0 ≤ chain e 1 := (Multiplicative.toAdd e.1.2.1.hom).2 (Fin.zero_le 1)
  simp only [ContinuousMap.comp_apply, ContinuousMap.fst_apply, ContinuousMap.snd_apply] at hs ht
  omega

theorem mpt_eq {m n : ℤ} (P : (Hs x y).MappingSpace (pt0 x y m) (pt0 x y n)) (h : m ≤ n) :
    mpt m n h = P := by
  obtain ⟨⟨f, e, u⟩, h0, h1⟩ := P
  have hs := val_path (ContinuousMap.fst.comp f)
  have ht := val_path (ContinuousMap.snd.comp f)
  simp only [ContinuousMap.comp_apply, ContinuousMap.fst_apply, ContinuousMap.snd_apply] at hs ht
  have e0 : val (f 1).1 = m := by rw [h1]; rfl
  have e1 : val (f 1).2 = n := by rw [h1]; rfl
  have e2 : val (f 0).1 = chain e 0 := by rw [h0]; rfl
  have e3 : val (f 0).2 = chain e 1 := by rw [h0]; rfl
  have he : pt1 x y m n h = e := ext1 (funext fun i => by
    fin_cases i
    · exact (e0.symm.trans (hs 1 0)).trans e2
    · exact (e1.symm.trans (ht 1 0)).trans e3)
  subst he
  refine Subtype.ext (Prod.ext (ContinuousMap.ext fun t => ?_) rfl)
  exact Prod.ext (ext0 ((hs 1 t).symm.trans e0).symm) (ext0 ((ht 1 t).symm.trans e1).symm)

@[instance_reducible]
def bicat : Bicategory.{0, 0} Pt where
  Hom _ _ := ℤ
  id _ := (0 : ℤ)
  comp (m n : ℤ) := m + n
  homCategory _ _ := (inferInstance : Category ℤ)
  whiskerLeft := fun {_ _ _} (f : ℤ) {_ _} η => homOfLE (by have := leOfHom η; omega)
  whiskerRight := fun {_ _ _} {_ _} η (h : ℤ) => homOfLE (by have := leOfHom η; omega)
  associator (f g h : ℤ) := eqToIso (add_assoc f g h)
  leftUnitor (f : ℤ) := eqToIso (zero_add f)
  rightUnitor (f : ℤ) := eqToIso (add_zero f)
  whiskerLeft_id := by intros; exact Subsingleton.elim _ _
  whiskerLeft_comp := by intros; exact Subsingleton.elim _ _
  id_whiskerLeft := by intros; exact Subsingleton.elim _ _
  comp_whiskerLeft := by intros; exact Subsingleton.elim _ _
  id_whiskerRight := by intros; exact Subsingleton.elim _ _
  comp_whiskerRight := by intros; exact Subsingleton.elim _ _
  whiskerRight_id := by intros; exact Subsingleton.elim _ _
  whiskerRight_comp := by intros; exact Subsingleton.elim _ _
  whisker_assoc := by intros; exact Subsingleton.elim _ _
  whisker_exchange := by intros; exact Subsingleton.elim _ _
  pentagon := by intros; exact Subsingleton.elim _ _
  triangle := by intros; exact Subsingleton.elim _ _

theorem map02 (σ : ComposableArrows (BC 0) 2) :
    (Multiplicative.toAdd (σ.map' 0 2)).1 0 =
      (Multiplicative.toAdd (σ.map' 0 1)).1 0 + (Multiplicative.toAdd (σ.map' 1 2)).1 0 := by
  rw [σ.map'_comp 0 1 2, SingleObj.comp_as_mul, toAdd_mul]
  exact add_comm _ _

end

theorem oneCells_distinct (x y : Pt) : pt0 x y 0 ≠ pt0 x y 1 :=
  fun h => absurd (congrArg val h) (show ¬ ((0 : ℤ) = 1) by decide)

theorem comp_read_off (x y z : Pt) (σ : (level barZ 2).obj fun _ => op ⦋0⦌)
    (f : homSpace barZ x y fun _ => op ⦋0⦌) (g : homSpace barZ y z fun _ => op ⦋0⦌)
    (h : homSpace barZ x z fun _ => op ⦋0⦌)
    (hf : f.1.2.1 = (((curryAt 0 barZ).map (δ (n := 1) 2).op).app _).hom.hom σ)
    (hg : g.1.2.1 = (((curryAt 0 barZ).map (δ (n := 1) 0).op).app _).hom.hom σ)
    (hh : h.1.2.1 = (((curryAt 0 barZ).map (δ (n := 1) 1).op).app _).hom.hom σ) :
    val f + val g = val h := by
  unfold val
  rw [hf, hg, hh]
  exact (map02 σ).symm




end QT.Witnesses.AlgebraicTopology.SimplicialSpace.NFoldSegal.Truncation
