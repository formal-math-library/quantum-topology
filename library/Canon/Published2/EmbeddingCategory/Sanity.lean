import Canon.AlgebraicTopology.Quasicategory.Operad.Btop
import Canon.Published2.EmbeddingCategory
import Canon.Published2.EmbeddingCategory.Hom.Sanity

/-!
# Tests of the category of embeddings of discs
-/

namespace Published2.EmbeddingCategorySanity

universe u

open CategoryTheory InfinityCat EmbeddingCategory Topology

variable {N : Type*} [TopologicalSpace N] {k l m n : FinPtd.{u}}

/-- The embeddings of a canonical morphism are identity maps. -/
theorem inert_apply (α : m ⟶ n) (hα : OperadicNerve.IsInert α) {i j} (hi : α i = some j) (x : N) :
    ((inert (N := N) α hα).2 j).1 (⟨i, hi⟩, x) = x :=
  rfl

variable [LocallyCompactSpace N]

/-- The map of pointed sets of a composite is the composite. -/
theorem comp_fst (f : Hom N l m) (g : Hom N m n) : (comp (f, g)).1 = f.1 ≫ g.1 :=
  rfl

/-- When the first morphism sends `i` to `j` and the second one `j` to `k`, the composite embeds the
copy of `N` numbered `i` by first the one and then the other embedding. -/
theorem comp_apply (f : Hom N l m) (g : Hom N m n) {i : Fin l.card} {j : Fin m.card}
    {k : Fin n.card} (hi : f.1 i = some j) (hj : g.1 j = some k)
    (h : (comp (f, g)).1 i = some k) (x : N) :
    ((comp (f, g)).2 k).1 (⟨i, h⟩, x) = (g.2 k).1 (⟨j, hj⟩, (f.2 j).1 (⟨i, hi⟩, x)) := by
  have key {a} (ha : f.1 i = some a) (hak : g.1 a = some k) :
      (g.2 k).1 (⟨a, hak⟩, (f.2 a).1 (⟨i, ha⟩, x)) =
        (g.2 k).1 (⟨j, hj⟩, (f.2 j).1 (⟨i, hi⟩, x)) := by
    obtain rfl := Option.some.inj (ha.symm.trans hi)
    rfl
  exact key _ _

/-- An identity of pointed sets is inert. -/
theorem isInert_id (n : FinPtd.{u}) : OperadicNerve.IsInert (𝟙 n) :=
  fun j => ⟨j, rfl, fun _ h => Option.some.inj h⟩

/-- The canonical morphism over an identity is a left identity of the composition. -/
theorem inert_id_comp (f : Hom N m n) : comp (inert (𝟙 m) (isInert_id m), f) = f :=
  hom_ext rfl fun _ _ _ hg x => comp_apply _ f rfl hg _ x

/-- The canonical morphism over an identity is a right identity of the composition. -/
theorem comp_inert_id (f : Hom N m n) : comp (f, inert (𝟙 n) (isInert_id n)) = f :=
  hom_ext (Category.comp_id f.1) fun _ _ _ hg x => comp_apply f _ hg rfl _ x

/-- The composition is associative. -/
theorem comp_assoc (f : Hom N k l) (g : Hom N l m) (h : Hom N m n) :
    comp (comp (f, g), h) = comp (f, comp (g, h)) := by
  refine hom_ext (Category.assoc f.1 g.1 h.1) fun i j hf hg x => ?_
  obtain ⟨b, hb, hj⟩ := Option.bind_eq_some_iff.1 hf
  obtain ⟨a, ha, hab⟩ := Option.bind_eq_some_iff.1 hb
  have hgh : (comp (g, h)).1 a = some j := Option.bind_eq_some_iff.2 ⟨b, hab, hj⟩
  exact ((comp_apply _ h hb hj hf x).trans
    (congrArg (fun y => (h.2 j).1 (⟨b, hj⟩, y)) (comp_apply f g ha hab hb x))).trans
      ((comp_apply f _ ha hgh hg x).trans (comp_apply g h hab hj hgh _)).symm

noncomputable section BTop

/-- The embedding of the copy `i` given by a morphism that sends `i` to `j`. -/
private def restrict {N : Type*} [TopologicalSpace N] {m n : FinPtd.{u}} {α : m ⟶ n}
    {i : Fin m.card} {j : Fin n.card} (h : α i = some j)
    (f : ∀ j, {e : C({i // α i = some j} × N, N) // IsOpenEmbedding e}) : EmbeddingSpace N N :=
  ⟨(f j).1.comp (.prodMk (.const N ⟨i, h⟩) (.id N)), .of_continuous_injective_isOpenMap
    (by fun_prop) ((f j).2.injective.comp (Prod.mk_right_injective _))
      (isOpenMap_prod_of_discrete_left.1 (f j).2.isOpenMap _)⟩

private theorem continuous_restrict {N : Type*} [TopologicalSpace N] {m n : FinPtd.{u}} {α : m ⟶ n}
    {i : Fin m.card} {j : Fin n.card} (h : α i = some j) :
    Continuous (restrict (N := N) h) :=
  Continuous.subtype_mk ((ContinuousMap.continuous_precomp _).comp
    (continuous_apply j).subtype_val) _

variable {k l m n : ℕ}

private theorem exists_eq_some {f : BTop.obj k m ⟶ BTop.obj k n} {i : Fin m} {j : Fin n}
    (h : (f.hom i).map Sigma.fst = some j) :
    ∃ e : EmbeddingSpace (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin k)),
      f.hom i = some ⟨j, e⟩ := by
  obtain ⟨⟨_, e⟩, he, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨e, he⟩

/-- The morphism of copies of `ℝᵏ` given by a morphism of the topological category from which the
operad `BTop(k)` is made. -/
private def ofTensor (f : BTop.obj k m ⟶ BTop.obj k n) :
    Hom (EuclideanSpace ℝ (Fin k)) (.of.{u} m) (.of n) :=
  ⟨fun i => (f.hom i).map Sigma.fst, fun j =>
    have hf := continuous_prod_of_discrete_left.2 fun i : {i // (f.hom i).map Sigma.fst = some j} =>
      (exists_eq_some i.2).choose.1.continuous
    ⟨⟨fun x => (exists_eq_some x.1.2).choose.1 x.2, hf⟩, .of_continuous_injective_isOpenMap hf (by
      rintro ⟨a, x⟩ ⟨b, y⟩ h
      obtain rfl : a = b := by
        by_contra hab
        exact Set.disjoint_left.1 (f.property.2 a b j _ _ (fun h => hab (Subtype.ext h))
          (exists_eq_some a.2).choose_spec (exists_eq_some b.2).choose_spec) ⟨x, h⟩ ⟨y, rfl⟩
      exact Prod.ext rfl ((exists_eq_some a.2).choose.2.injective h))
      (isOpenMap_prod_of_discrete_left.2 fun i => (exists_eq_some i.2).choose.2.isOpenMap)⟩⟩

private theorem ofTensor_apply {f : BTop.obj k m ⟶ BTop.obj k n} {i : Fin m} {j : Fin n}
    {e : EmbeddingSpace (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin k))}
    (h : f.hom i = some ⟨j, e⟩) (hi) (x) : ((ofTensor.{u} f).2 j).1 (⟨i, hi⟩, x) = e.1 x := by
  have h' := (exists_eq_some hi).choose_spec.symm.trans h
  have : (exists_eq_some hi).choose = e := eq_of_heq (Sigma.mk.inj (Option.some.inj h')).2
  exact congrArg (fun e => e.1 x) this

/-- The morphism of the topological category from which the operad `BTop(k)` is made, for a morphism
of copies of `ℝᵏ`. -/
private def toTensor (f : Hom (EuclideanSpace ℝ (Fin k)) (.of.{u} m) (.of n)) :
    BTop.obj k m ⟶ BTop.obj k n :=
  have key {i : Fin m} {j : Fin n}
      {e : EmbeddingSpace (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin k))}
      (h : (f.1 i).pmap (fun j h => (⟨j, restrict h f.2⟩ : Σ _ : Fin n, _)) (fun _ h => h) =
        some ⟨j, e⟩) : ∃ h : f.1 i = some j, e = restrict h f.2 := by
    obtain ⟨_, hj, _, h'⟩ := Option.pmap_eq_some_iff.1 h
    obtain ⟨rfl, h'⟩ := Sigma.mk.inj h'
    exact ⟨hj, eq_of_heq h'⟩
  ⟨fun i => (f.1 i).pmap (fun j h => ⟨j, restrict h f.2⟩) fun _ h => h, by
    refine ⟨fun i j e h => e.2.injective, fun a b j e e' hab h h' => ?_⟩
    obtain ⟨ha, rfl⟩ := key h
    obtain ⟨hb, rfl⟩ := key h'
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    exact hab (congrArg (fun p => p.1.1) ((f.2 j).2.injective hy)).symm⟩

private theorem toTensor_apply {f : Hom (EuclideanSpace ℝ (Fin k)) (.of.{u} m) (.of n)} {i : Fin m}
    {j : Fin n} (h : f.1 i = some j) : (toTensor f).hom i = some ⟨j, restrict h f.2⟩ := by
  have key {o : Option (Fin n)} (h' : o = some j) (H : ∀ a, o = some a → f.1 i = some a) :
      o.pmap (fun j h => (⟨j, restrict h f.2⟩ : Σ _ : Fin n, _)) H = some ⟨j, restrict h f.2⟩ := by
    subst h'
    rfl
  exact key h _

private theorem toTensor_none {f : Hom (EuclideanSpace ℝ (Fin k)) (.of.{u} m) (.of n)} {i : Fin m}
    (h : f.1 i = none) : (toTensor f).hom i = none := by
  have key {o : Option (Fin n)} (h' : o = none) (H : ∀ a, o = some a → f.1 i = some a) :
      o.pmap (fun j h => (⟨j, restrict h f.2⟩ : Σ _ : Fin n, _)) H = none := by
    subst h'
    rfl
  exact key h _

private theorem toTensor_ofTensor (f : BTop.obj k m ⟶ BTop.obj k n) :
    toTensor (ofTensor.{u} f) = f := by
  refine WideSubcategory.hom_ext _ (funext fun i => ?_)
  rcases h : f.hom i with _ | ⟨j, e⟩
  · exact toTensor_none (congrArg (Option.map Sigma.fst) h)
  · have h' : (ofTensor.{u} f).1 i = some j := congrArg (Option.map Sigma.fst) h
    refine (toTensor_apply h').trans (congrArg some (Sigma.ext rfl (heq_of_eq ?_)))
    exact Subtype.ext (ContinuousMap.ext fun x => ofTensor_apply.{u} h h' x)

private theorem ofTensor_toTensor (f : Hom (EuclideanSpace ℝ (Fin k)) (.of.{u} m) (.of n)) :
    ofTensor (toTensor f) = f := by
  refine hom_ext (funext fun i => ?_) fun i j _ hg x => ofTensor_apply.{u} (toTensor_apply hg) _ x
  rcases h : f.1 i with _ | j
  · exact congrArg (Option.map Sigma.fst) (toTensor_none h)
  · exact congrArg (Option.map Sigma.fst) (toTensor_apply h)

private theorem continuous_toTensor :
    Continuous (toTensor : Hom (EuclideanSpace ℝ (Fin k)) (.of.{u} m) (.of n) → _) := by
  refine continuous_induced_rng.2 (continuous_induced_rng.2 (continuous_pi fun i => ?_))
  refine continuous_sigma fun α => ?_
  rcases h : α i with _ | j
  · exact (continuous_const (y := Sum.inr PUnit.unit)).congr fun f =>
      (congrArg (Equiv.optionEquivSumPUnit _) (toTensor_none (f := ⟨α, f⟩) h)).symm
  · have hj : Continuous (fun e => .inl ⟨j, e⟩ : _ →
        (Σ _ : Fin n, EmbeddingSpace (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin k))) ⊕
          PUnit) := continuous_inl.comp continuous_sigmaMk
    exact (hj.comp (continuous_restrict h)).congr fun f =>
      (congrArg (Equiv.optionEquivSumPUnit _) (toTensor_apply (f := ⟨α, f⟩) h)).symm

private theorem continuous_ofTensor :
    Continuous (ofTensor.{u} : (BTop.obj k m ⟶ BTop.obj k n) → _) := by
  have hs (i : Fin m) : Continuous fun f : BTop.obj k m ⟶ BTop.obj k n =>
      Equiv.optionEquivSumPUnit.{0} _ (f.hom i) := by
    have h1 : Continuous fun f : BTop.obj k m ⟶ BTop.obj k n => f.hom := continuous_induced_dom
    have h2 : Continuous fun (f : (BTop.obj k m).obj ⟶ (BTop.obj k n).obj) i =>
      Equiv.optionEquivSumPUnit.{0} _ (f i) := continuous_induced_dom
    exact (continuous_apply i).comp (h2.comp h1)
  have hl : IsLocallyConstant fun f : BTop.obj k m ⟶ BTop.obj k n => (ofTensor.{u} f).1 := by
    let _ : TopologicalSpace (Option (Fin n)) := ⊥
    have : DiscreteTopology (Option (Fin n)) := ⟨rfl⟩
    refine (IsLocallyConstant.iff_continuous (X := _) (Y := Fin m → Option (Fin n)) _).2
      (continuous_pi fun i => ?_)
    have h : Continuous (Sum.elim (fun p => some p.1) fun _ => none :
        (Σ _ : Fin n, EmbeddingSpace (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin k))) ⊕
          PUnit → Option (Fin n)) :=
      .sumElim (continuous_sigma fun j => continuous_const (y := some j)) continuous_const
    refine (h.comp (hs i)).congr fun f => ?_
    show _ = (f.hom i).map Sigma.fst
    rcases hf : f.hom i with _ | _ <;> simp [hf]
  refine continuous_iff_continuousAt.2 fun f => ?_
  refine ContinuousOn.continuousAt (continuousOn_iff_continuous_domRestrict.2 ?_)
    ((hl.isOpen_fiber (ofTensor.{u} f).1).mem_nhds rfl)
  refine continuous_of_fst (fun g => g.2) fun i j hi => ?_
  have h : Continuous (Sum.elim (fun p => p.2.1) fun _ => .id _ :
      (Σ _ : Fin n, EmbeddingSpace (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin k))) ⊕
        PUnit → C(_, _)) :=
    .sumElim (continuous_sigma fun _ => continuous_subtype_val) continuous_const
  refine (((h.comp (hs i)).comp continuous_fst.subtype_val).eval continuous_snd).congr fun p => ?_
  obtain ⟨e, he⟩ := exists_eq_some ((congrFun p.1.2 i).trans hi)
  refine Eq.trans ?_ (ofTensor_apply.{u} he _ _).symm
  simp [he]

/-- **Euclidean spaces.**  For `ℝᵏ` these are the spaces of morphisms of the topological category
from which the operad `BTop(k)` is made, with the same composition. -/
theorem exists_homeomorph_btop (k : ℕ) : ∃ F : ∀ m n : ℕ, (BTop.obj k m ⟶ BTop.obj k n) ≃ₜ
    Hom (EuclideanSpace ℝ (Fin k)) (.of.{u} m) (.of n),
    (∀ m n f i, (F m n f).1 i = (f.hom i).map Sigma.fst) ∧
    (∀ m n f i j (e : EmbeddingSpace (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin k))),
      f.hom i = some ⟨j, e⟩ → ∀ hi x, ((F m n f).2 j).1 (⟨i, hi⟩, x) = e.1 x) ∧
    ∀ l m n f g, F l n (f ≫ g) = comp (F l m f, F m n g) := by
  refine ⟨fun m n => ⟨⟨ofTensor, toTensor, toTensor_ofTensor, ofTensor_toTensor⟩,
    continuous_ofTensor, continuous_toTensor⟩, fun _ _ _ _ => rfl,
    fun m n f i j e h hi x => ofTensor_apply.{u} h hi x, fun l m n f g => ?_⟩
  refine hom_ext (funext fun i => ?_) fun i j hf hg x => ?_
  · show Option.map _ (Option.bind (f.hom i) _) = Option.bind (Option.map _ (f.hom i)) _
    rcases f.hom i with _ | ⟨a, _⟩
    · rfl
    · show Option.map _ (Option.map _ (g.hom a)) = Option.map _ (g.hom a)
      rcases g.hom a with _ | _ <;> rfl
  · obtain ⟨a, ha, hj⟩ := Option.bind_eq_some_iff.1 hg
    obtain ⟨e, he⟩ := exists_eq_some ha
    obtain ⟨e', he'⟩ := exists_eq_some hj
    have h : (f ≫ g).hom i = some ⟨j, e'.1.comp e.1, e'.2.comp e.2⟩ :=
      (congrArg (Option.bind · _) he).trans (congrArg (Option.map _) he')
    refine (ofTensor_apply.{u} h hf x).trans (.trans ?_ (comp_apply _ _ ha hj hg x).symm)
    exact .trans (congrArg e'.1 (ofTensor_apply.{u} he ha x).symm)
      (ofTensor_apply.{u} he' hj _).symm

end BTop

end Published2.EmbeddingCategorySanity
