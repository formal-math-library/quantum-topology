import Canon.Published2.EmbeddingCategory.Hom
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Tests of the spaces of morphisms given by embeddings of discs
-/

namespace Published2.EmbeddingCategorySanity

universe u

open CategoryTheory InfinityCat Topology EmbeddingCategory

variable {N : Type*} [TopologicalSpace N] {m n : FinPtd.{u}}

/-- Two morphisms are equal when they are given by the same map of pointed sets and by the same
embeddings. -/
theorem hom_ext {f g : Hom N m n} (h : f.1 = g.1) (h' : ∀ i j (hf : f.1 i = some j)
    (hg : g.1 i = some j) x, (f.2 j).1 (⟨i, hf⟩, x) = (g.2 j).1 (⟨i, hg⟩, x)) : f = g := by
  obtain ⟨α, f⟩ := f
  obtain ⟨β, g⟩ := g
  obtain rfl : α = β := h
  exact congrArg (Sigma.mk α) <| funext fun j => Subtype.ext <|
    ContinuousMap.ext fun ⟨⟨i, hi⟩, x⟩ => h' i j hi hi x

/-- Equal morphisms have the same embeddings. -/
theorem congr_apply {f g : Hom N m n} (h : f = g) {i j} (hf : f.1 i = some j)
    (hg : g.1 i = some j) (x : N) : (f.2 j).1 (⟨i, hf⟩, x) = (g.2 j).1 (⟨i, hg⟩, x) := by
  subst h
  rfl

/-- A family of morphisms over one map of pointed sets is continuous when its embeddings are
continuous in the parameter and the point together. -/
theorem continuous_of_fst {T : Type*} [TopologicalSpace T] {f : T → Hom N m n} {α : m ⟶ n}
    (hf : ∀ t, (f t).1 = α) (h : ∀ i j (hi : α i = some j),
      Continuous fun p : T × N => ((f p.1).2 j).1 (⟨i, (congrFun (hf p.1) i).trans hi⟩, p.2)) :
    Continuous f := by
  have key {β : m ⟶ n} (e : β = α)
      (g : ∀ j, {e : C({i // β i = some j} × N, N) // IsOpenEmbedding e}) {i j}
      (hα : α i = some j) (hβ : β i = some j) (x : N) :
      ((e ▸ g : ∀ j, {e : C({i // α i = some j} × N, N) // IsOpenEmbedding e}) j).1 (⟨i, hα⟩, x) =
        (g j).1 (⟨i, hβ⟩, x) := by
    subst e
    rfl
  have hg {β : m ⟶ n} (e : β = α)
      (g : ∀ j, {e : C({i // β i = some j} × N, N) // IsOpenEmbedding e}) :
      (⟨β, g⟩ : Hom N m n) = ⟨α, e ▸ g⟩ := by
    subst e
    rfl
  rw [show f = fun t => ⟨α, hf t ▸ (f t).2⟩ from funext fun t => hg (hf t) (f t).2]
  refine continuous_sigmaMk.comp (continuous_pi fun j => Continuous.subtype_mk
    (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _)
  have : Continuous fun q : {i // α i = some j} × (T × N) =>
      ((f q.2.1).2 j).1 (⟨q.1.1, (congrFun (hf q.2.1) q.1).trans q.1.2⟩, q.2.2) :=
    continuous_prod_of_discrete_left.2 fun i => h i j i.2
  exact (this.comp (f := fun x : T × ({i // α i = some j} × N) => (x.2.1, (x.1, x.2.2)))
    (by fun_prop)).congr fun x => (key _ _ _ _ _).symm

/-- There is one morphism from the object without copies of the space. -/
theorem nonempty_unique : Nonempty (Unique (Hom N (.of.{u} 0) n)) := by
  have (α : Fin 0 → Option (Fin n.card)) (j) : IsEmpty ({i : Fin 0 // α i = some j} × N) :=
    ⟨fun x => x.1.1.elim0⟩
  refine ⟨⟨⟨⟨Fin.elim0, fun j => ⟨⟨fun x => x.1.1.elim0, ?_⟩, ?_⟩⟩⟩, fun f =>
    hom_ext (funext fun i => i.elim0) fun i => i.elim0⟩⟩
  · exact continuous_of_discreteTopology
  · exact .of_continuous_injective_isOpenMap continuous_of_discreteTopology
      (fun x => x.1.1.elim0) fun s _ => by simp [Set.eq_empty_of_isEmpty s]

/-- An open embedding of the space in itself, as a morphism. -/
def ofEmbedding (e : C(N, N)) (he : IsOpenEmbedding e) : Hom N (.of.{u} 1) (.of 1) :=
  ⟨some, fun j => ⟨e.comp .snd, he.comp <| by
    have : Unique {i : Fin 1 // some i = some j} := ⟨⟨⟨j, rfl⟩⟩, fun _ => Subsingleton.elim _ _⟩
    exact (Homeomorph.uniqueProd _ N).isOpenEmbedding⟩⟩

/-- Any number of copies of a Euclidean space of positive dimension fit in one. -/
theorem exists_fold (d m : ℕ) :
    ∃ f : Hom (EuclideanSpace ℝ (Fin (d + 1))) (.of.{u} m) (.of 1), f.1 = fun _ => some 0 := by
  let e (i : Fin m) :=
    OpenPartialHomeomorph.univBall (EuclideanSpace.single (0 : Fin (d + 1)) (2 * i : ℝ)) 1
  have he (i : Fin m) : IsOpenEmbedding (e i) :=
    (e i).isOpenEmbedding (OpenPartialHomeomorph.univBall_source _ _)
  have hb (i : Fin m) (x) :
      e i x ∈ Metric.ball (EuclideanSpace.single (0 : Fin (d + 1)) (2 * i : ℝ)) 1 := by
    rw [← OpenPartialHomeomorph.univBall_target _ one_pos]
    exact (e i).map_source (by simp [e])
  have hd (i k : Fin m) (hik : i ≠ k) (x y) : e i x ≠ e k y := by
    intro h
    have h1 := (dist_triangle_left _ _ _).trans_lt (add_lt_add (hb i x) (h ▸ hb k y))
    rw [PiLp.dist_single_same, Real.dist_eq, ← mul_sub, abs_mul] at h1
    have h2 : (1 : ℝ) ≤ |(i : ℝ) - k| := by
      have : (i : ℤ) - k ≠ 0 := sub_ne_zero.2 (by exact_mod_cast Fin.val_ne_of_ne hik)
      exact_mod_cast Int.one_le_abs this
    norm_num at h1
    linarith
  refine ⟨⟨fun _ => some 0, fun j => ⟨⟨fun x => e x.1.1 x.2, ?_⟩, ?_⟩⟩, rfl⟩
  · exact continuous_prod_of_discrete_left.2 fun i => (he i.1).continuous
  · refine .of_continuous_injective_isOpenMap
      (continuous_prod_of_discrete_left.2 fun i => (he i.1).continuous) ?_
        (isOpenMap_prod_of_discrete_left.2 fun i => (he i.1).isOpenMap)
    rintro ⟨⟨i, hi⟩, x⟩ ⟨⟨k, hk⟩, y⟩ h
    obtain rfl : i = k := by_contra fun hik => hd i k hik x y h
    exact Prod.ext rfl ((he i).injective h)

/-- Two copies of a compact connected space do not fit in one. -/
theorem ne_fold [CompactSpace N] [ConnectedSpace N] [T2Space N] (f : Hom N (.of.{u} 2) (.of 1)) :
    f.1 ≠ fun _ => some 0 := by
  intro hf
  let i (a : Fin 2) : {i : Fin 2 // f.1 i = some 0} := ⟨a, congrFun hf a⟩
  have hr : Set.range (fun x => (f.2 0).1 (i 1, x)) = Set.univ :=
    IsClopen.eq_univ ⟨(isCompact_range (by fun_prop)).isClosed,
      (isOpenMap_prod_of_discrete_left.1 (f.2 0).2.isOpenMap (i 1)).isOpen_range⟩
        (Set.range_nonempty _)
  obtain ⟨x⟩ := (inferInstance : Nonempty N)
  obtain ⟨y, hy⟩ := hr.ge (Set.mem_univ ((f.2 0).1 (i 0, x)))
  exact Fin.zero_ne_one (congrArg Subtype.val (Prod.ext_iff.1 ((f.2 0).2.injective hy)).1).symm

/-- For a point, the Euclidean space of dimension zero, there are three morphisms: they forget one
of the two copies, or both. -/
theorem card_point : Nat.card (Hom (EuclideanSpace ℝ (Fin 0)) (.of.{u} 2) (.of 1)) = 3 := by
  let S := {α : Fin 2 → Option (Fin 1) // α ≠ fun _ => some 0}
  have hS : Nat.card S = 3 := by simp [S]
  rw [← hS]
  refine Nat.card_congr (.ofBijective (fun f => ⟨f.1, ne_fold f⟩) ⟨?_, fun ⟨α, hα⟩ => ?_⟩)
  · rintro ⟨α, f⟩ ⟨β, g⟩ h
    obtain rfl : α = β := congrArg Subtype.val h
    exact congrArg (Sigma.mk α) <| funext fun j => Subtype.ext <| ContinuousMap.ext fun x =>
      Subsingleton.elim _ _
  · refine ⟨⟨α, fun j => ⟨.snd, .of_continuous_injective_isOpenMap continuous_snd ?_
      isOpenMap_snd⟩⟩, rfl⟩
    rintro ⟨⟨i, hi⟩, x⟩ ⟨⟨k, hk⟩, y⟩ h
    obtain rfl : j = 0 := Subsingleton.elim _ _
    obtain rfl : i = k := by
      by_contra hik
      refine hα (funext fun l => ?_)
      obtain rfl | rfl : l = i ∨ l = k := by omega
      · exact hi
      · exact hk
    exact Prod.ext rfl h

section line

private theorem isOpenMap_of_injective {f : ℝ → ℝ} (hf : Continuous f) (h : Function.Injective f) :
    IsOpenMap f := by
  have key {g : ℝ → ℝ} (hg : Continuous g) (h : StrictMono g) : IsOpenMap g :=
    Real.isTopologicalBasis_Ioo_rat.isOpenMap_iff.2 fun s hs => by
      simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hs
      obtain ⟨a, b, _, rfl⟩ := hs
      rw [hg.image_Ioo_of_strictMono h]
      exact isOpen_Ioo
  obtain h | h := hf.strictMono_of_inj h
  · exact key hf h
  · simpa [Function.comp_def] using
      (Homeomorph.neg ℝ).isOpenMap.comp (key hf.neg fun x y hxy => neg_lt_neg (h hxy))

/-- The image of a point of the copy `i` under a morphism that keeps this copy. -/
private noncomputable def eval (i : Fin m.card) (x : ℝ) (f : Hom ℝ m n) : ℝ :=
  if h : ∃ j, f.1 i = some j then (f.2 h.choose).1 (⟨i, h.choose_spec⟩, x) else 0

private theorem eval_eq {i : Fin m.card} {x : ℝ} {f : Hom ℝ m n} {j} (h : f.1 i = some j) :
    eval i x f = (f.2 j).1 (⟨i, h⟩, x) := by
  have h' : ∃ j, f.1 i = some j := ⟨j, h⟩
  have key {k} (hk : f.1 i = some k) : (f.2 k).1 (⟨i, hk⟩, x) = (f.2 j).1 (⟨i, h⟩, x) := by
    obtain rfl := Option.some.inj (hk.symm.trans h)
    rfl
  exact (dif_pos h').trans (key _)

private theorem continuous_eval' (i : Fin m.card) (x : ℝ) :
    Continuous (eval (m := m) (n := n) i x) := by
  refine continuous_sigma fun α => ?_
  by_cases h : ∃ j, α i = some j
  · obtain ⟨j, h⟩ := h
    have : Continuous fun f : ∀ j, {e : C({i // α i = some j} × ℝ, ℝ) // IsOpenEmbedding e} =>
        (f j).1 (⟨i, h⟩, x) :=
      (continuous_eval_const (F := C({i // α i = some j} × ℝ, ℝ)) _).comp
        (continuous_apply j).subtype_val
    exact this.congr fun f => (eval_eq (f := ⟨α, f⟩) h).symm
  · exact continuous_const.congr fun f => (dif_neg h).symm

/-- **The line.**  Two morphisms between copies of the line are joined by a path when they have the
same map of pointed sets and put the points of the copies that go to one line in the same order.
This order is given by the order of the copies and by the orientation of each of them. -/
theorem joined_iff {f g : Hom ℝ m n} :
    Joined f g ↔ ∃ h : f.1 = g.1, ∀ j (a b : {i // f.1 i = some j}) (x y : ℝ),
      (f.2 j).1 (a, x) < (f.2 j).1 (b, y) ↔
        (g.2 j).1 (⟨a, h ▸ a.2⟩, x) < (g.2 j).1 (⟨b, h ▸ b.2⟩, y) := by
  constructor
  · rintro ⟨γ⟩
    have hl : IsLocallyConstant fun f : Hom ℝ m n => f.1 := by
      let _ : TopologicalSpace (m ⟶ n) := ⊥
      have : DiscreteTopology (m ⟶ n) := ⟨rfl⟩
      exact (IsLocallyConstant.iff_continuous _).2 (continuous_sigma fun _ => continuous_const)
    have hγ (t) : (γ t).1 = f.1 := by
      simpa using (hl.comp_continuous γ.continuous).apply_eq_of_preconnectedSpace t 0
    have h : f.1 = g.1 := by simpa using (hγ 1).symm
    refine ⟨h, fun j a b x y => ?_⟩
    rw [← eval_eq a.2, ← eval_eq b.2, ← eval_eq (f := g), ← eval_eq (f := g)]
    by_cases hab : (a, x) = (b, y)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab
      simp
    have hφ : Continuous fun t => eval b y (γ t) - eval a x (γ t) :=
      ((continuous_eval' _ _).comp γ.continuous).sub ((continuous_eval' _ _).comp γ.continuous)
    have h0 (t) : eval b y (γ t) - eval a x (γ t) ≠ 0 := by
      rw [sub_ne_zero, eval_eq ((congrFun (hγ t) _).trans b.2),
        eval_eq ((congrFun (hγ t) _).trans a.2)]
      intro h
      obtain ⟨h1, h2⟩ := Prod.mk.inj (((γ t).2 j).2.injective h)
      exact hab (Prod.ext (Subtype.ext (congrArg Subtype.val h1).symm) h2.symm)
    constructor
    · intro h1
      by_contra h2
      obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge (c := 0) hφ ⟨1, by simpa using h2⟩
        ⟨0, by simpa using h1.le⟩
      exact h0 t ht
    · intro h1
      by_contra h2
      obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge (c := 0) hφ ⟨0, by simpa using h2⟩
        ⟨1, by simpa using h1.le⟩
      exact h0 t ht
  · obtain ⟨α, f⟩ := f
    obtain ⟨β, g⟩ := g
    rintro ⟨h, hfg⟩
    obtain rfl : α = β := h
    have hinj (t : unitInterval) (j) :
        Function.Injective fun p => (1 - t : ℝ) * (f j).1 p + t * (g j).1 p := by
      have key {p q} (h : (f j).1 p < (f j).1 q) : (1 - t : ℝ) * (f j).1 p + t * (g j).1 p <
          (1 - t : ℝ) * (f j).1 q + t * (g j).1 q := by
        have h' : (g j).1 p < (g j).1 q := (hfg j p.1 q.1 p.2 q.2).1 h
        obtain ht | ht := t.2.1.eq_or_lt
        · simpa [← ht] using h
        · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h.le (sub_nonneg.2 t.2.2))
            (mul_lt_mul_of_pos_left h' ht)
      intro p q h
      by_contra hpq
      obtain h1 | h1 := lt_or_gt_of_ne ((f j).2.injective.ne hpq)
      · exact (key h1).ne h
      · exact (key h1).ne' h
    let F (t : unitInterval) : Hom ℝ m n := ⟨α, fun j =>
      ⟨⟨fun p => (1 - t : ℝ) * (f j).1 p + t * (g j).1 p, by fun_prop⟩,
        .of_continuous_injective_isOpenMap (by fun_prop) (hinj t j)
          (isOpenMap_prod_of_discrete_left.2 fun i =>
            isOpenMap_of_injective (by fun_prop) ((hinj t j).comp (Prod.mk_right_injective i)))⟩⟩
    have hF : Continuous F := continuous_of_fst (α := α) (fun _ => rfl) fun i j hi => by
      have h (e : C({i // α i = some j} × ℝ, ℝ)) :
          Continuous fun p : unitInterval × ℝ => e (⟨i, hi⟩, p.2) := by fun_prop
      exact ((continuous_const.sub continuous_fst.subtype_val).mul (h (f j).1)).add
        (continuous_fst.subtype_val.mul (h (g j).1))
    refine ⟨⟨⟨F, hF⟩, ?_, ?_⟩⟩ <;>
      exact congrArg (Sigma.mk α) (funext fun j => Subtype.ext (ContinuousMap.ext fun p => by simp))

/-- **A reflection.**  The embeddings can reverse the orientation of the line.  Then they are not
joined to the identity map. -/
theorem not_joined_neg : ¬ Joined (ofEmbedding.{u} (.id ℝ) .id)
    (ofEmbedding ⟨Neg.neg, continuous_neg⟩ (Homeomorph.neg ℝ).isOpenEmbedding) := fun h => by
  obtain ⟨_, h⟩ := joined_iff.1 h
  have : (0 : ℝ) < 1 ↔ -(0 : ℝ) < -1 := h 0 ⟨0, rfl⟩ ⟨0, rfl⟩ 0 1
  norm_num at this

end line

end Published2.EmbeddingCategorySanity
