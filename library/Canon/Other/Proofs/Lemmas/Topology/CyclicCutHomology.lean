import Canon.Other.Proofs.Lemmas.Topology.CyclicCutCover
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.OpenPartition
import Mathlib.Data.Finsupp.Basic

/-!
# Homology of the infinite cyclic cover of a cut space

The Mayer–Vietoris sequence of the cut cover: with the sheets over the two pieces as coordinates
its homology is spanned by finitely supported families of classes of `M` and `N`, the relations
come from families of classes of the two sides, and the shift of the family is the deck
transformation. When a side has the homology of the collar, this is a presentation by two maps
`A` and `B` with relation `A - T⁻¹ B`.
-/

noncomputable section

open Set Topology Finsupp

namespace Canon

section Sum

variable {A W ι : Type} [TopologicalSpace A] [TopologicalSpace W] {n : ℕ}

/-- The sum of the classes pushed forward by a family of maps, as a homomorphism on finitely
supported families. -/
def sumMap (f : ι → C(A, W)) (n : ℕ) : (ι →₀ ReducedHomology A n) →+ ReducedHomology W n :=
  liftAddHom fun i ↦ reducedMap (f i) n

/-- The sum map on a family with one member. -/
lemma sumMap_single (f : ι → C(A, W)) (i : ι) (a : ReducedHomology A n) :
    sumMap f n (single i a) = reducedMap (f i) n a :=
  liftAddHom_apply_single _ _ _

/-- Pushing a sum of classes forward is the sum for the composed maps. -/
lemma reducedMap_sumMap {Z : Type} [TopologicalSpace Z] (g : C(W, Z)) (f : ι → C(A, W))
    (a : ι →₀ ReducedHomology A n) :
    reducedMap g n (sumMap f n a) = sumMap (fun i ↦ g.comp (f i)) n a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single i a => rw [sumMap_single, sumMap_single, reducedMap_comp]

/-- Sums for maps that factor through a family indexed elsewhere. -/
lemma sumMap_comp {A' κ : Type} [TopologicalSpace A'] (f : κ → C(A', W)) (σ : ι → κ)
    (j : C(A, A')) (g : ι → C(A, W)) (hg : ∀ i, g i = (f (σ i)).comp j)
    (a : ι →₀ ReducedHomology A n) :
    sumMap g n a = sumMap f n (mapDomain σ (mapRange.addMonoidHom (reducedMap j n) a)) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, mapDomain_add, ha, hb]
  | single i a =>
    rw [mapRange.addMonoidHom_apply, mapRange_single, mapDomain_single, sumMap_single,
      sumMap_single, hg, reducedMap_comp]

/-- The same without a change of index. -/
lemma sumMap_comp_self {A' : Type} [TopologicalSpace A'] (f : ι → C(A', W)) (j : C(A, A'))
    (g : ι → C(A, W)) (hg : ∀ i, g i = (f i).comp j) (a : ι →₀ ReducedHomology A n) :
    sumMap g n a = sumMap f n (mapRange.addMonoidHom (reducedMap j n) a) := by
  rw [sumMap_comp f id j g hg, mapDomain_id]

/-- Disjoint open pieces give an injective sum. -/
lemma sumMap_injective {f : ι → C(A, W)} (hf : ∀ i, IsOpenEmbedding (f i))
    (hdisj : Pairwise fun i j ↦ Disjoint (range (f i)) (range (f j)))
    (hcov : ∀ w, ∃ i, w ∈ range (f i)) : Function.Injective (sumMap f n) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha ↦ Finsupp.ext fun i ↦ ?_
  by_cases hi : i ∈ a.support
  · rw [sumMap, liftAddHom_apply] at ha
    exact eq_zero_of_sum_reducedMap_eq_zero (P := fun _ ↦ A) hf hdisj hcov ha hi
  · exact notMem_support_iff.1 hi

/-- Disjoint open pieces give a surjective sum in positive degrees. -/
lemma sumMap_surjective {f : ι → C(A, W)} (hf : ∀ i, IsOpenEmbedding (f i))
    (hdisj : Pairwise fun i j ↦ Disjoint (range (f i)) (range (f j)))
    (hcov : ∀ w, ∃ i, w ∈ range (f i)) : Function.Surjective (sumMap f (n + 1)) := fun x ↦ by
  obtain ⟨s, a, rfl⟩ := exists_eq_sum_reducedMap (P := fun _ ↦ A) hf hdisj hcov x
  exact ⟨∑ i ∈ s, single i (a i), by simp [sumMap_single]⟩

end Sum

namespace CyclicCut

variable {X : Type} [TopologicalSpace X] (c : CyclicCut X) {n : ℕ}

/-- The part of the cover over `M`. -/
def overM : Set c.Cover := c.proj ⁻¹' c.M

/-- The part of the cover over the collar. -/
def overN : Set c.Cover := c.proj ⁻¹' c.N

/-- The part over `M` is open. -/
lemma isOpen_overM : IsOpen c.overM := c.isOpen_M.preimage c.proj.continuous

/-- The part over the collar is open. -/
lemma isOpen_overN : IsOpen c.overN := c.isOpen_N.preimage c.proj.continuous

/-- The two parts cover. -/
lemma overM_union_overN : c.overM ∪ c.overN = univ := by
  rw [overM, overN, ← preimage_union, c.union_eq, preimage_univ]

/-- A point over a point of a set lies over the set. -/
lemma mem_preimage_proj {e : c.Cover} {x : X} {S : Set X} (h : c.proj e = x) (hx : x ∈ S) :
    e ∈ c.proj ⁻¹' S := Set.mem_preimage.2 (h.symm ▸ hx)

/-- The sheets of `M` in the part over `M`. -/
def liftM (k : ℤ) : C(↥c.M, ↥c.overM) :=
  ⟨fun x ↦ ⟨c.sheetM k x, c.mem_preimage_proj (c.proj_sheetM k x) x.2⟩, by fun_prop⟩

/-- The sheets of the collar in the part over it. -/
def liftN (k : ℤ) : C(↥c.N, ↥c.overN) :=
  ⟨fun x ↦ ⟨c.sheetN k x, c.mem_preimage_proj (c.proj_sheetN k x) x.2⟩, by fun_prop⟩

/-- The sheets of `P` in the part over both pieces. -/
def liftP (k : ℤ) : C(↥c.P, ↥(c.overM ∩ c.overN)) :=
  ⟨fun x ↦ ⟨c.sheetM k (Set.inclusion c.P_subset_M x),
    c.mem_preimage_proj (x := x.1) (c.proj_sheetM k (Set.inclusion c.P_subset_M x))
      (c.P_subset_M x.2),
    c.mem_preimage_proj (x := x.1) (c.proj_sheetM k (Set.inclusion c.P_subset_M x))
      (c.P_subset_N x.2)⟩,
    ((c.sheetM k).continuous.comp (continuous_inclusion c.P_subset_M)).subtype_mk _⟩

/-- The sheets of `Q` in the part over both pieces. -/
def liftQ (k : ℤ) : C(↥c.Q, ↥(c.overM ∩ c.overN)) :=
  ⟨fun x ↦ ⟨c.sheetM k (Set.inclusion c.Q_subset_M x),
    c.mem_preimage_proj (x := x.1) (c.proj_sheetM k (Set.inclusion c.Q_subset_M x))
      (c.Q_subset_M x.2),
    c.mem_preimage_proj (x := x.1) (c.proj_sheetM k (Set.inclusion c.Q_subset_M x))
      (c.Q_subset_N x.2)⟩,
    ((c.sheetM k).continuous.comp (continuous_inclusion c.Q_subset_M)).subtype_mk _⟩

private lemma isOpenEmbedding_inclusion_of_isOpen {W : Type} [TopologicalSpace W] {S U : Set W}
    (hS : IsOpen S) (h : S ⊆ U) : IsOpenEmbedding (Set.inclusion h) :=
  ⟨IsEmbedding.inclusion h, by
    rw [Set.range_inclusion h]
    exact hS.preimage continuous_subtype_val⟩

private lemma isOpenEmbedding_codRestrict {A W : Type} [TopologicalSpace A] [TopologicalSpace W]
    {S : Set W} {g : A → W} (f : C(A, ↥S)) (hfg : ∀ x, (f x : W) = g x)
    (hg : IsOpenEmbedding g) : IsOpenEmbedding f := by
  have he : Subtype.val ∘ f = g := funext hfg
  refine ⟨IsEmbedding.of_comp f.continuous continuous_subtype_val (by rw [he]; exact hg.1), ?_⟩
  rw [show range f = Subtype.val ⁻¹' range g by
    ext w
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, (hfg x).symm.trans (congrArg Subtype.val hx)⟩,
      fun ⟨x, hx⟩ ↦ ⟨x, Subtype.ext ((hfg x).trans hx)⟩⟩]
  exact hg.isOpen_range.preimage continuous_subtype_val

/-- The sheets of `M` are open embeddings. -/
lemma isOpenEmbedding_liftM (k : ℤ) : IsOpenEmbedding (c.liftM k) :=
  isOpenEmbedding_codRestrict _ (fun _ ↦ rfl) (c.isOpenEmbedding_sheet true k)

/-- The sheets of the collar are open embeddings. -/
lemma isOpenEmbedding_liftN (k : ℤ) : IsOpenEmbedding (c.liftN k) :=
  isOpenEmbedding_codRestrict _ (fun _ ↦ rfl) (c.isOpenEmbedding_sheet false k)

/-- The sheets of `M` are disjoint. -/
lemma disjoint_liftM : Pairwise fun k l ↦ Disjoint (range (c.liftM k)) (range (c.liftM l)) :=
  fun k l hkl ↦ Set.disjoint_left.2 fun _ ⟨x, hx⟩ ⟨y, hy⟩ ↦ hkl <| by
    have h : c.sheetM k x = c.sheetM l y := congrArg Subtype.val (hx.trans hy.symm)
    exact (c.label_sheet true k x).symm.trans
      ((congrArg (c.label true) h).trans (c.label_sheet true l y))

/-- The sheets of the collar are disjoint. -/
lemma disjoint_liftN : Pairwise fun k l ↦ Disjoint (range (c.liftN k)) (range (c.liftN l)) :=
  fun k l hkl ↦ Set.disjoint_left.2 fun _ ⟨x, hx⟩ ⟨y, hy⟩ ↦ hkl <| by
    have h : c.sheetN k x = c.sheetN l y := congrArg Subtype.val (hx.trans hy.symm)
    exact (c.label_sheet false k x).symm.trans
      ((congrArg (c.label false) h).trans (c.label_sheet false l y))

/-- The sheets of `M` fill the part over it. -/
lemma cover_liftM (w : c.overM) : ∃ k, w ∈ range (c.liftM k) :=
  ⟨c.label true w, ⟨c.proj w, w.2⟩, Subtype.ext (c.sheet_label true w.2)⟩

/-- The sheets of the collar fill the part over it. -/
lemma cover_liftN (w : c.overN) : ∃ k, w ∈ range (c.liftN k) :=
  ⟨c.label false w, ⟨c.proj w, w.2⟩, Subtype.ext (c.sheet_label false w.2)⟩

/-- The sheets of the two sides as one family. -/
def liftSide : ∀ i : ℤ × Bool, C(↥(cond i.2 c.P c.Q), ↥(c.overM ∩ c.overN))
  | (k, true) => c.liftP k
  | (k, false) => c.liftQ k

/-- The sheets of the sides are open embeddings. -/
lemma isOpenEmbedding_liftSide : ∀ i, IsOpenEmbedding (c.liftSide i)
  | (k, true) => isOpenEmbedding_codRestrict (c.liftP k) (fun _ ↦ rfl)
      ((c.isOpenEmbedding_sheet true k).comp
        (isOpenEmbedding_inclusion_of_isOpen c.isOpen_P c.P_subset_M))
  | (k, false) => isOpenEmbedding_codRestrict (c.liftQ k) (fun _ ↦ rfl)
      ((c.isOpenEmbedding_sheet true k).comp
        (isOpenEmbedding_inclusion_of_isOpen c.isOpen_Q c.Q_subset_M))

/-- The sheets of the sides lie over the sides. -/
lemma proj_liftSide : ∀ i x, c.proj (c.liftSide i x).1 = x.1
  | (k, true), _ => c.proj_sheetM k _
  | (k, false), _ => c.proj_sheetM k _

/-- The label on a sheet of a side. -/
lemma label_liftSide : ∀ i x, c.label true (c.liftSide i x).1 = i.1
  | (k, true), _ => c.label_sheet true k _
  | (k, false), _ => c.label_sheet true k _

/-- The sheets of the sides are disjoint. -/
lemma disjoint_liftSide :
    Pairwise fun i j ↦ Disjoint (range (c.liftSide i)) (range (c.liftSide j)) := fun i j hij ↦
  Set.disjoint_left.2 fun w ⟨x, hx⟩ ⟨y, hy⟩ ↦ hij <| by
    have h := congrArg Subtype.val (hx.trans hy.symm)
    have hk := (c.label_liftSide i x).symm.trans ((congrArg (c.label true) h).trans
      (c.label_liftSide j y))
    have hp := (c.proj_liftSide i x).symm.trans ((congrArg c.proj h).trans (c.proj_liftSide j y))
    rcases i with ⟨k, _ | _⟩ <;> rcases j with ⟨l, _ | _⟩ <;> simp only [Prod.mk.injEq]
    · exact ⟨hk, trivial⟩
    · exact absurd (Set.mem_of_eq_of_mem hp y.2) (Set.disjoint_right.1 c.disjoint x.2)
    · exact absurd (Set.mem_of_eq_of_mem hp y.2) (Set.disjoint_left.1 c.disjoint x.2)
    · exact ⟨hk, trivial⟩

/-- The sheets of the sides fill the part over both pieces. -/
lemma cover_liftSide (w : ↥(c.overM ∩ c.overN)) : ∃ i, w ∈ range (c.liftSide i) := by
  have hM : c.sheetM (c.label true w) ⟨c.proj w, w.2.1⟩ = w := c.sheet_label true w.2.1
  rcases (show c.proj w ∈ c.P ∪ c.Q from c.inter_eq ▸ w.2) with h | h
  · exact ⟨(c.label true w, true), ⟨c.proj w, h⟩, Subtype.ext hM⟩
  · exact ⟨(c.label true w, false), ⟨c.proj w, h⟩, Subtype.ext hM⟩

/-- Every class of positive degree over both pieces is a sum of classes of the two sides. -/
lemma exists_eq_sumMap_sides (y : ReducedHomology ↥(c.overM ∩ c.overN) (n + 1)) :
    ∃ (u : ℤ →₀ ReducedHomology c.P (n + 1)) (v : ℤ →₀ ReducedHomology c.Q (n + 1)),
      sumMap c.liftP _ u + sumMap c.liftQ _ v = y := by
  obtain ⟨s, a, rfl⟩ := exists_eq_sum_reducedMap c.isOpenEmbedding_liftSide c.disjoint_liftSide
    c.cover_liftSide y
  induction s using Finset.cons_induction with
  | empty => exact ⟨0, 0, by simp⟩
  | cons i s hi ih =>
    obtain ⟨u, v, huv⟩ := ih
    rw [Finset.sum_cons, ← huv]
    rcases i with ⟨k, _ | _⟩
    · exact ⟨u, (single k (a (k, false)) : ℤ →₀ ReducedHomology c.Q (n + 1)) + v, by
        rw [map_add, sumMap_single]
        exact add_left_comm _ _ _⟩
    · exact ⟨(single k (a (k, true)) : ℤ →₀ ReducedHomology c.P (n + 1)) + u, v, by
        rw [map_add, sumMap_single]
        exact add_assoc _ _ _⟩

/-- The classes of `M` in the sheets, summed in the cover. -/
def sumM (n : ℕ) : (ℤ →₀ ReducedHomology c.M n) →+ ReducedHomology c.Cover n :=
  sumMap c.sheetM n

/-- The classes of the collar in the sheets, summed in the cover. -/
def sumN (n : ℕ) : (ℤ →₀ ReducedHomology c.N n) →+ ReducedHomology c.Cover n :=
  sumMap c.sheetN n

/-- The inclusion of the side `P` in `M` on families of classes. -/
def mapPM (n : ℕ) : (ℤ →₀ ReducedHomology c.P n) →+ (ℤ →₀ ReducedHomology c.M n) :=
  mapRange.addMonoidHom (reducedMap (ContinuousMap.inclusion c.P_subset_M) n)

/-- The inclusion of the side `Q` in `M` on families of classes. -/
def mapQM (n : ℕ) : (ℤ →₀ ReducedHomology c.Q n) →+ (ℤ →₀ ReducedHomology c.M n) :=
  mapRange.addMonoidHom (reducedMap (ContinuousMap.inclusion c.Q_subset_M) n)

/-- The inclusion of the side `P` in the collar on families of classes. -/
def mapPN (n : ℕ) : (ℤ →₀ ReducedHomology c.P n) →+ (ℤ →₀ ReducedHomology c.N n) :=
  mapRange.addMonoidHom (reducedMap (ContinuousMap.inclusion c.P_subset_N) n)

/-- The inclusion of the side `Q` in the collar on families of classes, one sheet up. -/
def mapQN (n : ℕ) : (ℤ →₀ ReducedHomology c.Q n) →+ (ℤ →₀ ReducedHomology c.N n) :=
  (mapDomain.addMonoidHom (· + 1)).comp
    (mapRange.addMonoidHom (reducedMap (ContinuousMap.inclusion c.Q_subset_N) n))

/-- A family of classes of the sides seen over `M`. -/
lemma reducedMap_overM_sumMap_sides (u : ℤ →₀ ReducedHomology c.P n)
    (v : ℤ →₀ ReducedHomology c.Q n) :
    reducedMap (ContinuousMap.inclusion (Set.inter_subset_left (t := c.overN))) n
        (sumMap c.liftP _ u + sumMap c.liftQ _ v) =
      sumMap c.liftM n (c.mapPM n u + c.mapQM n v) := by
  rw [map_add, map_add, reducedMap_sumMap, reducedMap_sumMap]
  congr 1
  · refine sumMap_comp_self c.liftM (ContinuousMap.inclusion c.P_subset_M) _ (fun k ↦ ?_) u
    exact ContinuousMap.ext fun x ↦ Subtype.ext rfl
  · refine sumMap_comp_self c.liftM (ContinuousMap.inclusion c.Q_subset_M) _ (fun k ↦ ?_) v
    exact ContinuousMap.ext fun x ↦ Subtype.ext rfl

/-- A family of classes of the sides seen over the collar. -/
lemma reducedMap_overN_sumMap_sides (u : ℤ →₀ ReducedHomology c.P n)
    (v : ℤ →₀ ReducedHomology c.Q n) :
    reducedMap (ContinuousMap.inclusion (Set.inter_subset_right (s := c.overM))) n
        (sumMap c.liftP _ u + sumMap c.liftQ _ v) =
      sumMap c.liftN n (c.mapPN n u + c.mapQN n v) := by
  rw [map_add, map_add, reducedMap_sumMap, reducedMap_sumMap]
  congr 1
  · exact sumMap_comp_self c.liftN _ _
      (fun k ↦ ContinuousMap.ext fun x ↦
        Subtype.ext (ContinuousMap.congr_fun (c.sheetM_comp_P k) x)) u
  · exact sumMap_comp c.liftN (· + 1) (ContinuousMap.inclusion c.Q_subset_N) _
      (fun k ↦ ContinuousMap.ext fun x ↦
        Subtype.ext (ContinuousMap.congr_fun (c.sheetM_comp_Q k) x)) v

/-- When no class over both pieces dies over each of them, the classes of the sheets span the
homology of the cover one degree up. -/
theorem exists_sumM_add_sumN_eq
    (hinj : ∀ y : ReducedHomology ↥(c.overM ∩ c.overN) n,
      reducedMap (ContinuousMap.inclusion Set.inter_subset_left) n y =
          (0 : ReducedHomology c.overM n) →
        reducedMap (ContinuousMap.inclusion Set.inter_subset_right) n y =
          (0 : ReducedHomology c.overN n) → y = 0)
    (x : ReducedHomology c.Cover (n + 1)) :
    ∃ a b, c.sumM (n + 1) a + c.sumN (n + 1) b = x := by
  have hx := reducedMap_inclusion_connectingMap c.isOpen_overM c.isOpen_overN
    c.overM_union_overN x
  obtain ⟨u, v, rfl⟩ := exists_eq_add_of_connectingMap_eq_zero c.isOpen_overM c.isOpen_overN
    c.overM_union_overN (hinj _ hx.1 hx.2)
  obtain ⟨a, rfl⟩ := sumMap_surjective c.isOpenEmbedding_liftM c.disjoint_liftM c.cover_liftM u
  obtain ⟨b, rfl⟩ := sumMap_surjective c.isOpenEmbedding_liftN c.disjoint_liftN c.cover_liftN v
  refine ⟨a, b, ?_⟩
  rw [reducedMap_sumMap, reducedMap_sumMap]
  rfl

/-- The relations between the classes of the sheets come from the two sides. -/
theorem exists_of_sumM_add_sumN_eq_zero {a : ℤ →₀ ReducedHomology c.M (n + 1)}
    {b : ℤ →₀ ReducedHomology c.N (n + 1)} (h : c.sumM (n + 1) a + c.sumN (n + 1) b = 0) :
    ∃ u v, c.mapPM (n + 1) u + c.mapQM (n + 1) v = a ∧
      c.mapPN (n + 1) u + c.mapQN (n + 1) v = -b := by
  have h' : reducedMap (subtypeInclusion c.overM) _ (sumMap c.liftM (n + 1) a) +
      reducedMap (subtypeInclusion c.overN) _ (sumMap c.liftN (n + 1) b) = 0 := by
    rw [reducedMap_sumMap, reducedMap_sumMap]
    exact h
  obtain ⟨y, hy₁, hy₂⟩ := exists_inter_of_add_eq_zero c.isOpen_overM c.isOpen_overN
    c.overM_union_overN h'
  obtain ⟨u, v, rfl⟩ := c.exists_eq_sumMap_sides y
  rw [c.reducedMap_overM_sumMap_sides] at hy₁
  rw [c.reducedMap_overN_sumMap_sides, ← map_neg] at hy₂
  exact ⟨u, v, sumMap_injective c.isOpenEmbedding_liftM c.disjoint_liftM c.cover_liftM hy₁,
    sumMap_injective c.isOpenEmbedding_liftN c.disjoint_liftN c.cover_liftN hy₂⟩

/-- In degree zero no class over both pieces dies over each when the sides are path connected. -/
theorem eq_zero_of_dies_zero [PathConnectedSpace c.P] [PathConnectedSpace c.Q]
    {y : ReducedHomology ↥(c.overM ∩ c.overN) 0}
    (h₁ : reducedMap (ContinuousMap.inclusion Set.inter_subset_left) 0 y =
      (0 : ReducedHomology c.overM 0))
    (h₂ : reducedMap (ContinuousMap.inclusion Set.inter_subset_right) 0 y =
      (0 : ReducedHomology c.overN 0)) : y = 0 := by
  obtain ⟨z, rfl⟩ := reducedClass_surjective y
  have : ∀ i : ℤ × Bool, PathConnectedSpace ↥(cond i.2 c.P c.Q) := fun i ↦ by
    rcases i with ⟨k, _ | _⟩ <;> assumption
  obtain ⟨s, hs, hz⟩ := exists_eq_sum_pullChain c.isOpenEmbedding_liftSide c.disjoint_liftSide
    c.cover_liftSide z.1
  let e : ℤ × Bool → ℤ := fun i ↦
    chainAugmentation ↥(cond i.2 c.P c.Q) (pullChain (c.liftSide i) 0 z.1)
  have he : ∀ i ∉ s, e i = 0 := fun i hi ↦ by simp [e, hs i hi]
  -- the coefficient sum of the image in one sheet over a piece
  have haug : ∀ {A : Type} [TopologicalSpace A] {S : Set c.Cover} (f : ℤ → C(A, ↥S))
      (hf : ∀ k, IsOpenEmbedding (f k))
      (hdisj : Pairwise fun k l ↦ Disjoint (range (f k)) (range (f l)))
      (hcov : ∀ w, ∃ k, w ∈ range (f k))
      (g : C(↥(c.overM ∩ c.overN), ↥S)) (σ : ℤ × Bool → ℤ)
      (j : ∀ i : ℤ × Bool, C(↥(cond i.2 c.P c.Q), A))
      (hj : ∀ i, g.comp (c.liftSide i) = (f (σ i)).comp (j i))
      (_ : reducedMap g 0 (reducedClass z) = 0) (k : ℤ),
      ∑ i ∈ s with σ i = k, e i = 0 := by
    intro A _ S f hf hdisj hcov g σ j hj hg k
    obtain ⟨w, hw⟩ := reducedClass_eq_zero.1 hg
    have hpull := congrArg (chainAugmentation A) (congrArg (pullChain (f k) 0) hw)
    rw [pullChain_singularBoundary (hf k).isEmbedding (isClopen_range_piece hf hdisj hcov k),
      chainAugmentation_boundary] at hpull
    change (0 : ℤ) = chainAugmentation A (pullChain (f k) 0 (pushChain g 0 z.1)) at hpull
    rw [← hz, map_sum, map_sum, map_sum] at hpull
    rw [Finset.sum_filter]
    refine Eq.trans ?_ hpull.symm
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← pushChain_comp, hj, pushChain_comp]
    split_ifs with hik
    · rw [hik, pullChain_pushChain (hf k).injective, chainAugmentation_pushChain]
    · rw [pullChain_pushChain_of_disjoint (hdisj (Ne.symm hik)), map_zero]
  have hM := haug c.liftM c.isOpenEmbedding_liftM c.disjoint_liftM c.cover_liftM
    (ContinuousMap.inclusion Set.inter_subset_left) Prod.fst
    (fun i ↦ match i with
      | (_, true) => ContinuousMap.inclusion c.P_subset_M
      | (_, false) => ContinuousMap.inclusion c.Q_subset_M)
    (fun i ↦ by rcases i with ⟨k, _ | _⟩ <;> rfl) h₁
  have hN := haug c.liftN c.isOpenEmbedding_liftN c.disjoint_liftN c.cover_liftN
    (ContinuousMap.inclusion Set.inter_subset_right) (fun i ↦ cond i.2 i.1 (i.1 + 1))
    (fun i ↦ match i with
      | (_, true) => ContinuousMap.inclusion c.P_subset_N
      | (_, false) => ContinuousMap.inclusion c.Q_subset_N)
    (fun i ↦ by
      rcases i with ⟨k, _ | _⟩
      · exact ContinuousMap.ext fun x ↦
          Subtype.ext (ContinuousMap.congr_fun (c.sheetM_comp_Q k) x)
      · exact ContinuousMap.ext fun x ↦
          Subtype.ext (ContinuousMap.congr_fun (c.sheetM_comp_P k) x)) h₂
  have hpair : ∀ (σ : ℤ × Bool → ℤ) (k : ℤ) (p q : ℤ × Bool), p ≠ q →
      (∀ i, σ i = k ↔ i = p ∨ i = q) → ∑ i ∈ s with σ i = k, e i = e p + e q := by
    intro σ k p q hpq hiff
    rw [← Finset.sum_pair (f := e) hpq]
    refine Finset.sum_subset (fun i hi ↦ ?_) fun i hi hi' ↦ he i fun his ↦ ?_
    · simpa using (hiff i).1 (Finset.mem_filter.1 hi).2
    · exact hi' (Finset.mem_filter.2 ⟨his, (hiff i).2 (by simpa using hi)⟩)
  have hsumM : ∀ k, e (k, true) + e (k, false) = 0 := fun k ↦ by
    rw [← hpair Prod.fst k _ _ (by simp) (fun i ↦ by rcases i with ⟨l, _ | _⟩ <;> simp), hM k]
  have hsumN : ∀ k, e (k + 1, true) + e (k, false) = 0 := fun k ↦ by
    rw [← hpair (fun i ↦ cond i.2 i.1 (i.1 + 1)) (k + 1) _ _ (by simp)
      (fun i ↦ by rcases i with ⟨l, _ | _⟩ <;> simp), hN (k + 1)]
  have hstep : ∀ k, e (k, true) = e (k + 1, true) := fun k ↦ by linarith [hsumM k, hsumN k]
  -- a constant family of finite support vanishes
  have hconst : ∀ k, e (k, true) = e (0, true) := fun k ↦ by
    induction k using Int.induction_on with
    | zero => rfl
    | succ m ih => rw [← hstep, ih]
    | pred m ih => rw [hstep, sub_add_cancel, ih]
  have hzero : ∀ k, e (k, true) = 0 := fun k ↦ by
    obtain ⟨l, hl⟩ := (s.image Prod.fst).exists_notMem
    rw [hconst k, ← hconst l]
    exact he _ fun h ↦ hl (Finset.mem_image_of_mem Prod.fst h)
  refine reducedClass_eq_zero.2 (exists_boundary_eq_of_pullChain c.isOpenEmbedding_liftSide
    c.disjoint_liftSide c.cover_liftSide fun i ↦ ?_)
  rcases i with ⟨k, _ | _⟩
  · exact show e (k, false) = 0 by linarith [hsumM k, hzero k]
  · exact hzero k

/-- The deck transformation shifts a family of classes by one sheet. -/
lemma deck_sumM (a : ℤ →₀ ReducedHomology c.M n) :
    reducedMap (c.deck : C(c.Cover, c.Cover)) n (c.sumM n a) =
      c.sumM n (mapDomain (· + 1) a) := by
  rw [sumM, reducedMap_sumMap,
    sumMap_comp c.sheetM (· + 1) (ContinuousMap.id _) _ (fun k ↦ c.deck_comp_sheetM k)]
  congr 2
  ext k
  simp [reducedMap_id]

section Presentation

variable (hP : Function.Bijective (reducedMap (ContinuousMap.inclusion c.P_subset_N) (n + 1)))
  (hQ : Function.Bijective (reducedMap (ContinuousMap.inclusion c.Q_subset_N) (n + 1)))

/-- The class in `M` on the side `P` of a class of the collar. -/
def sideP : ReducedHomology c.N (n + 1) →+ ReducedHomology c.M (n + 1) :=
  (reducedMap (ContinuousMap.inclusion c.P_subset_M) (n + 1)).comp
    (AddEquiv.ofBijective _ hP).symm.toAddMonoidHom

/-- The class in `M` on the side `Q` of a class of the collar. -/
def sideQ : ReducedHomology c.N (n + 1) →+ ReducedHomology c.M (n + 1) :=
  (reducedMap (ContinuousMap.inclusion c.Q_subset_M) (n + 1)).comp
    (AddEquiv.ofBijective _ hQ).symm.toAddMonoidHom

/-- The relation `A - T⁻¹ B` on families of classes of the collar. -/
def relation : (ℤ →₀ ReducedHomology c.N (n + 1)) →+ (ℤ →₀ ReducedHomology c.M (n + 1)) :=
  mapRange.addMonoidHom (c.sideP hP) -
    (mapDomain.addMonoidHom (· - 1)).comp (mapRange.addMonoidHom (c.sideQ hQ))

/-- The family of classes of `Q` one sheet below a given family of the collar. -/
def belowQ : (ℤ →₀ ReducedHomology c.N (n + 1)) →+ (ℤ →₀ ReducedHomology c.Q (n + 1)) :=
  (mapDomain.addMonoidHom (· - 1)).comp
    (mapRange.addMonoidHom (AddEquiv.ofBijective _ hQ).symm.toAddMonoidHom)

/-- The family of classes of `P` in the sheets of a given family of the collar. -/
def levelP : (ℤ →₀ ReducedHomology c.N (n + 1)) →+ (ℤ →₀ ReducedHomology c.P (n + 1)) :=
  mapRange.addMonoidHom (AddEquiv.ofBijective _ hP).symm.toAddMonoidHom

/-- The family below maps back to the given one. -/
lemma mapQN_belowQ (w : ℤ →₀ ReducedHomology c.N (n + 1)) :
    c.mapQN (n + 1) (c.belowQ hQ w) = w := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single k a => simp [mapQN, belowQ, AddEquiv.ofBijective_apply_symm_apply]

/-- The family on `P` maps back to the given one. -/
lemma mapPN_levelP (w : ℤ →₀ ReducedHomology c.N (n + 1)) :
    c.mapPN (n + 1) (c.levelP hP w) = w := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single k a => simp [mapPN, levelP, AddEquiv.ofBijective_apply_symm_apply]

/-- The relation through families on the two sides. -/
lemma relation_eq (w : ℤ →₀ ReducedHomology c.N (n + 1)) :
    c.relation hP hQ w = c.mapPM (n + 1) (c.levelP hP w) - c.mapQM (n + 1) (c.belowQ hQ w) := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]; abel
  | single k a => simp [relation, mapPM, mapQM, levelP, belowQ, sideP, sideQ]

include hP in
/-- Families on `P` inject in those of the collar. -/
lemma mapPN_injective : Function.Injective (c.mapPN (n + 1)) :=
  mapRange_injective _ (map_zero _) hP.1

include hQ in
/-- Families on `Q` inject in those of the collar. -/
lemma mapQN_injective : Function.Injective (c.mapQN (n + 1)) :=
  (mapDomain_injective (add_left_injective (1 : ℤ))).comp (mapRange_injective _ (map_zero _) hQ.1)

/-- Families of classes of the sides with matching images in the collar come from one family. -/
lemma eq_levelP_and_belowQ {u : ℤ →₀ ReducedHomology c.P (n + 1)}
    {v : ℤ →₀ ReducedHomology c.Q (n + 1)}
    (h : c.mapPN (n + 1) u + c.mapQN (n + 1) v = 0) :
    u = c.levelP hP (c.mapPN (n + 1) u) ∧ v = -c.belowQ hQ (c.mapPN (n + 1) u) :=
  ⟨c.mapPN_injective hP (c.mapPN_levelP hP _).symm, c.mapQN_injective hQ (by
    rw [map_neg, c.mapQN_belowQ]
    exact eq_neg_of_add_eq_zero_right h)⟩

include hP in
/-- The collar adds no classes of its own to those of the sheets of `M`. -/
lemma sumN_eq (b : ℤ →₀ ReducedHomology c.N (n + 1)) :
    c.sumN (n + 1) b = c.sumM (n + 1) (c.mapPM (n + 1) (c.levelP hP b)) := by
  conv_lhs => rw [← c.mapPN_levelP hP b]
  rw [sumN, sumM, mapPM, mapPN,
    ← sumMap_comp_self c.sheetM (ContinuousMap.inclusion c.P_subset_M)
      (fun k ↦ (c.sheetM k).comp (ContinuousMap.inclusion c.P_subset_M)) (fun _ ↦ rfl),
    ← sumMap_comp_self c.sheetN (ContinuousMap.inclusion c.P_subset_N)
      (fun k ↦ (c.sheetM k).comp (ContinuousMap.inclusion c.P_subset_M))
      (fun k ↦ c.sheetM_comp_P k)]

include hP in
/-- The classes of the sheets of `M` span, when one side has the homology of the collar and no
class over both pieces dies over each. -/
theorem sumM_surjective
    (hinj : ∀ y : ReducedHomology ↥(c.overM ∩ c.overN) n,
      reducedMap (ContinuousMap.inclusion Set.inter_subset_left) n y =
          (0 : ReducedHomology c.overM n) →
        reducedMap (ContinuousMap.inclusion Set.inter_subset_right) n y =
          (0 : ReducedHomology c.overN n) → y = 0) :
    Function.Surjective (c.sumM (n + 1)) := fun x ↦ by
  obtain ⟨a, b, rfl⟩ := c.exists_sumM_add_sumN_eq hinj x
  exact ⟨a + c.mapPM (n + 1) (c.levelP hP b), by rw [map_add, c.sumN_eq hP]⟩

/-- The relations between the classes of the sheets of `M` are the images of `A - T⁻¹ B`. -/
theorem sumM_eq_zero_iff {a : ℤ →₀ ReducedHomology c.M (n + 1)} :
    c.sumM (n + 1) a = 0 ↔ ∃ w, c.relation hP hQ w = a := by
  constructor
  · intro h
    have h' : c.sumM (n + 1) a + c.sumN (n + 1) 0 = 0 := by rw [map_zero, h, add_zero]
    obtain ⟨u, v, hM, hN⟩ := c.exists_of_sumM_add_sumN_eq_zero h'
    obtain ⟨hu, hv⟩ := c.eq_levelP_and_belowQ hP hQ (hN.trans neg_zero)
    refine ⟨c.mapPN (n + 1) u, ?_⟩
    rw [c.relation_eq hP hQ, ← hu, sub_eq_add_neg, ← map_neg, ← hv, hM]
  · rintro ⟨w, rfl⟩
    have hq : c.sumM (n + 1) (c.mapQM (n + 1) (c.belowQ hQ w)) = c.sumN (n + 1) w := by
      conv_rhs => rw [← c.mapQN_belowQ hQ w]
      rw [sumN, sumM, mapQM, mapQN]
      exact (sumMap_comp_self c.sheetM _ _ (fun _ ↦ rfl) _).symm.trans
        (sumMap_comp c.sheetN (· + 1) _ _ (fun k ↦ c.sheetM_comp_Q k) _)
    rw [c.relation_eq hP hQ, map_sub, hq, c.sumN_eq hP, sub_self]

end Presentation

section Base

/-- The two sides in the intersection of the pieces. -/
def inclSide : ∀ b : Bool, C(↥(cond b c.P c.Q), ↥(c.M ∩ c.N))
  | true => ContinuousMap.inclusion fun _ h ↦ c.inter_eq.ge (Or.inl h)
  | false => ContinuousMap.inclusion fun _ h ↦ c.inter_eq.ge (Or.inr h)

/-- The inclusion of a side does not move points. -/
lemma coe_inclSide : ∀ b x, (c.inclSide b x : X) = x
  | true, _ => rfl
  | false, _ => rfl

/-- The sides are open where the pieces meet. -/
lemma isOpenEmbedding_inclSide : ∀ b, IsOpenEmbedding (c.inclSide b)
  | true => isOpenEmbedding_inclusion_of_isOpen c.isOpen_P fun _ h ↦ c.inter_eq.ge (Or.inl h)
  | false => isOpenEmbedding_inclusion_of_isOpen c.isOpen_Q fun _ h ↦ c.inter_eq.ge (Or.inr h)

/-- The sides are disjoint where the pieces meet. -/
lemma disjoint_inclSide :
    Pairwise fun a b ↦ Disjoint (range (c.inclSide a)) (range (c.inclSide b)) := fun a b hab ↦
  Set.disjoint_left.2 fun _ ⟨x, hx⟩ ⟨y, hy⟩ ↦ by
    have hxy : (x : X) = y := (c.coe_inclSide a x).symm.trans
      ((congrArg Subtype.val (hx.trans hy.symm)).trans (c.coe_inclSide b y))
    rcases a with _ | _ <;> rcases b with _ | _
    · exact hab rfl
    · exact Set.disjoint_right.1 c.disjoint x.2 (Set.mem_of_eq_of_mem hxy y.2)
    · exact Set.disjoint_left.1 c.disjoint x.2 (Set.mem_of_eq_of_mem hxy y.2)
    · exact hab rfl

/-- The sides fill the intersection of the pieces. -/
lemma cover_inclSide (w : ↥(c.M ∩ c.N)) : ∃ b, w ∈ range (c.inclSide b) := by
  rcases c.inter_eq.le w.2 with h | h
  · exact ⟨true, ⟨w.1, h⟩, Subtype.ext rfl⟩
  · exact ⟨false, ⟨w.1, h⟩, Subtype.ext rfl⟩

/-- When the first homology of the cut space is cyclic and the two pieces are path connected, the
difference of the two side maps is onto the first homology of `M`. -/
theorem sideP_sub_sideQ_surjective [PathConnectedSpace c.M] [PathConnectedSpace c.N]
    (hP : Function.Bijective (reducedMap (ContinuousMap.inclusion c.P_subset_N) (0 + 1)))
    (hQ : Function.Bijective (reducedMap (ContinuousMap.inclusion c.Q_subset_N) (0 + 1)))
    (hp : c.P.Nonempty) (hq : c.Q.Nonempty)
    (hX : ∃ g : ReducedHomology X (0 + 1), ∀ x, ∃ k : ℤ, k • g = x) :
    Function.Surjective (c.sideP hP - c.sideQ hQ) := fun m ↦ by
  obtain ⟨p, hp⟩ := hp
  obtain ⟨q, hq⟩ := hq
  let pt : ∀ {A : Type} [TopologicalSpace A], A → singularChains A 0 := fun a ↦
    SingularSimplex.toChain (ContinuousMap.const _ a : SingularSimplex _ 0)
  let y : reducedCycles ↥(c.M ∩ c.N) 0 := ⟨pushChain (c.inclSide true) 0 (pt ⟨p, hp⟩) -
    pushChain (c.inclSide false) 0 (pt ⟨q, hq⟩), by
      show chainAugmentation _ _ = 0
      simp [pt]⟩
  have hdies : ∀ {A : Type} [TopologicalSpace A] [PathConnectedSpace A]
      (f : C(↥(c.M ∩ c.N), A)), reducedMap f 0 (reducedClass y) = 0 := fun f ↦
    (reducedMap_reducedClass f y).trans (reducedClass_eq_zero.2
      (exists_boundary_eq_of_chainAugmentation_eq_zero (reducedCyclesMap f 0 y).2))
  obtain ⟨x₀, hx₀⟩ := exists_connectingMap_eq c.isOpen_M c.isOpen_N c.union_eq
    (hdies (ContinuousMap.inclusion Set.inter_subset_left))
    (hdies (ContinuousMap.inclusion Set.inter_subset_right))
  have hy : ∀ k : ℤ, k • reducedClass y = 0 → k = 0 := fun k hk ↦ by
    rw [← map_zsmul] at hk
    obtain ⟨w, hw⟩ := reducedClass_eq_zero.1 hk
    have := congrArg (fun z ↦ chainAugmentation _ (pullChain (c.inclSide true) 0 z)) hw
    rw [pullChain_singularBoundary (c.isOpenEmbedding_inclSide true).isEmbedding
      (isClopen_range_piece c.isOpenEmbedding_inclSide c.disjoint_inclSide c.cover_inclSide true),
      chainAugmentation_boundary] at this
    simp only [AddSubgroup.coe_zsmul, y, map_zsmul, map_sub,
      pullChain_pushChain (c.isOpenEmbedding_inclSide true).injective,
      pullChain_pushChain_of_disjoint (c.disjoint_inclSide (show true ≠ false by decide)), pt,
      chainAugmentation_toChain, sub_zero, smul_eq_mul, mul_one] at this
    exact this.symm
  -- so the connecting map is injective on the cyclic group
  obtain ⟨g, hg⟩ := hX
  obtain ⟨k₀, rfl⟩ := hg x₀
  rw [map_zsmul] at hx₀
  have hzero : connectingMap c.isOpen_M c.isOpen_N c.union_eq 0
      (reducedMap (subtypeInclusion c.M) (0 + 1) m) = 0 := by
    obtain ⟨z, rfl⟩ := reducedClass_surjective m
    rw [reducedMap_reducedClass, ← map_zero (reducedClass (X := ↥(c.M ∩ c.N)) (n := 0))]
    refine connectingMap_reducedClass c.isOpen_M c.isOpen_N c.union_eq
      ⟨_, pushChain_mem (subtypeInclusion c.M) (fun x ↦ x.2) z.1, 0, zero_mem _,
        ⟨0, by rw [map_zero, add_zero, eq_comm, sub_eq_zero]; rfl⟩, ?_⟩
    rw [ZeroMemClass.coe_zero, map_zero, ← pushChain_singularBoundary,
      show singularBoundary c.M 0 z.1 = 0 from z.2, map_zero]
  obtain ⟨k, hk⟩ := hg (reducedMap (subtypeInclusion c.M) (0 + 1) m)
  rw [← hk, map_zsmul] at hzero
  rw [hy k (by rw [← hx₀, smul_comm, hzero, zsmul_zero]), zero_zsmul] at hk
  obtain ⟨w, hwM, hwN⟩ := exists_inter_of_add_eq_zero c.isOpen_M c.isOpen_N c.union_eq
    (u := m) (v := 0) (by rw [← hk, map_zero, add_zero])
  obtain ⟨s, a, rfl⟩ := exists_eq_sum_reducedMap c.isOpenEmbedding_inclSide c.disjoint_inclSide
    c.cover_inclSide w
  classical
  let u : ReducedHomology c.P (0 + 1) := if true ∈ s then a true else 0
  let v : ReducedHomology c.Q (0 + 1) := if false ∈ s then a false else 0
  have hs : ∑ b ∈ s, reducedMap (c.inclSide b) (0 + 1) (a b) =
      reducedMap (c.inclSide true) (0 + 1) u + reducedMap (c.inclSide false) (0 + 1) v := by
    have h₀ : ∑ b ∈ s, reducedMap (c.inclSide b) (0 + 1) (a b) =
        ∑ b, if b ∈ s then reducedMap (c.inclSide b) (0 + 1) (a b) else 0 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [h₀, Fintype.sum_bool]
    by_cases h₁ : true ∈ s <;> by_cases h₂ : false ∈ s <;> simp [u, v, h₁, h₂]
  rw [hs, map_add, ← reducedMap_comp, ← reducedMap_comp] at hwM hwN
  replace hwM : reducedMap (ContinuousMap.inclusion c.P_subset_M) (0 + 1) u +
      reducedMap (ContinuousMap.inclusion c.Q_subset_M) (0 + 1) v = m := hwM
  replace hwN : reducedMap (ContinuousMap.inclusion c.P_subset_N) (0 + 1) u +
      reducedMap (ContinuousMap.inclusion c.Q_subset_N) (0 + 1) v = 0 := hwN.trans neg_zero
  refine ⟨reducedMap (ContinuousMap.inclusion c.P_subset_N) (0 + 1) u, ?_⟩
  rw [AddMonoidHom.sub_apply, ← hwM]
  conv_lhs => arg 2; rw [eq_neg_of_add_eq_zero_left hwN, map_neg]
  rw [sub_neg_eq_add]
  exact congrArg₂ (· + ·)
    (congrArg (reducedMap _ (0 + 1)) ((AddEquiv.ofBijective _ hP).symm_apply_apply u))
    (congrArg (reducedMap _ (0 + 1)) ((AddEquiv.ofBijective _ hQ).symm_apply_apply v))

end Base

end CyclicCut

end Canon
