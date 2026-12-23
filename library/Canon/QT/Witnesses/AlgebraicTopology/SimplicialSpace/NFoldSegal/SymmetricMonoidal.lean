import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal.SymmetricMonoidal
import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal.SymmetricMonoidal.Sanity

open CategoryTheory Limits Opposite Simplicial SimplexCategory unitInterval Topology
open CategoryTheory.NFoldSimplicialObject

noncomputable section

namespace QT.Witnesses.AlgebraicTopology.SimplicialSpace.NFoldSegal.SymmetricMonoidal

/-- The constant sequences `[c] → M`. -/
def constSub (c : ℕ) (M : Type) [AddCommGroup M] : AddSubgroup (Fin (c + 1) → M) where
  carrier := {f | ∀ a b, f a = f b}
  add_mem' {f g} hf hg a b := by simp only [Pi.add_apply, hf a b, hg a b]
  zero_mem' _ _ := rfl
  neg_mem' {f} hf a b := by simp only [Pi.neg_apply, hf a b]

/-- `f ↦ g ∘ f ∘ θ` on sequences. -/
def barHom {c c' : ℕ} (θ : Fin (c' + 1) → Fin (c + 1)) {M M' : Type} [AddCommGroup M]
    [AddCommGroup M'] (g : M →+ M') : (Fin (c + 1) → M) →+ (Fin (c' + 1) → M') where
  toFun f a := g (f (θ a))
  map_zero' := funext fun _ => g.map_zero
  map_add' _ _ := funext fun _ => g.map_add _ _

/-- The induced map of bar constructions. -/
def barMap {c c' : ℕ} (θ : Fin (c' + 1) → Fin (c + 1)) {M M' : Type} [AddCommGroup M]
    [AddCommGroup M'] (g : M →+ M') :
    ((Fin (c + 1) → M) ⧸ constSub c M) →+ ((Fin (c' + 1) → M') ⧸ constSub c' M') :=
  QuotientAddGroup.map _ _ (barHom θ g) fun _ hf _ _ => congrArg g (hf _ _)

/-- The bar construction `([c], M) ↦ (Fin (c + 1) → M) ⧸ constants`, `B(M)_c ≅ M^c`. -/
def bar : SimplexCategoryᵒᵖ × AddCommGrpCat.{0} ⥤ AddCommGrpCat.{0} where
  obj x := AddCommGrpCat.of ((Fin (x.1.unop.len + 1) → x.2) ⧸ constSub x.1.unop.len x.2)
  map φ := AddCommGrpCat.ofHom (barMap φ.1.unop.toOrderHom φ.2.hom)
  map_id _ := AddCommGrpCat.hom_ext (QuotientAddGroup.addMonoidHom_ext _ rfl)
  map_comp _ _ := AddCommGrpCat.hom_ext (QuotientAddGroup.addMonoidHom_ext _ rfl)

/-- Dropping the first coordinate. -/
def tailF (N : ℕ) : (Fin (N + 1) → SimplexCategoryᵒᵖ) ⥤ (Fin N → SimplexCategoryᵒᵖ) :=
  Functor.pi' fun j => Pi.eval _ j.succ

/-- The iterated bar construction `B^N A` as an N-fold simplicial abelian group. -/
def T (A : Type) [AddCommGroup A] (N : ℕ) : (Fin N → SimplexCategoryᵒᵖ) ⥤ AddCommGrpCat.{0} :=
  match N with
  | 0 => (Functor.const _).obj (AddCommGrpCat.of A)
  | N + 1 => Functor.prod' (Pi.eval _ 0) (tailF N ⋙ T A N) ⋙ bar

/-- `B^N A` as a levelwise discrete N-fold simplicial space. -/
abbrev D (A : Type) [AddCommGroup A] (N : ℕ) : NFoldSimplicialObject N DeltaGenerated.{0} :=
  T A N ⋙ forget AddCommGrpCat ⋙ TopCat.discrete ⋙ TopCat.toDeltaGenerated

/-- Two sequences have the same class iff their difference is constant. -/
theorem mk_eq_mk_iff {c : ℕ} {M : Type} [AddCommGroup M] (f g : Fin (c + 1) → M) :
    (QuotientAddGroup.mk f : (Fin (c + 1) → M) ⧸ constSub c M) = QuotientAddGroup.mk g ↔
      ∀ a b, -f a + g a = -f b + g b :=
  QuotientAddGroup.eq

/-- `B(M)_c` is a point when `c = 0` or `M` is a point. -/
theorem subsingleton_bar {c : ℕ} {M : Type} [AddCommGroup M] (h : c = 0 ∨ Subsingleton M) :
    Subsingleton ((Fin (c + 1) → M) ⧸ constSub c M) := by
  refine ⟨fun q q' => ?_⟩
  obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective q
  obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective q'
  refine (mk_eq_mk_iff f g).2 fun a b => ?_
  rcases h with rfl | h
  · rw [show a = b from Fin.ext (by have := a.isLt; have := b.isLt; omega)]
  · exact Subsingleton.elim _ _

/-- `B^N A` is a point at every multi-index with a coordinate `[0]`. -/
theorem subsingleton_T (A : Type) [AddCommGroup A] (N : ℕ) :
    ∀ (k : Fin N → SimplexCategoryᵒᵖ) (j : Fin N), (k j).unop.len = 0 →
      Subsingleton ((T A N).obj k) := by
  induction N with
  | zero => exact fun _ j => j.elim0
  | succ N ih =>
    intro k j hj
    refine Fin.cases (fun hj => ?_) (fun j hj => ?_) j hj
    · exact subsingleton_bar (M := (T A N).obj ((tailF N).obj k)) (Or.inl hj)
    · exact subsingleton_bar (c := (k 0).unop.len) (M := (T A N).obj ((tailF N).obj k))
        (Or.inr (ih _ j hj))

/-- The Segal condition for a simplicial abelian group: a point in degree `0`, and the spine
maps `S_{n+1} → (S_1)^{n+1}` bijective. -/
def GSegal (S : SimplexCategoryᵒᵖ ⥤ AddCommGrpCat.{0}) : Prop :=
  Subsingleton (S.obj (op ⦋0⦌)) ∧ ∀ n : ℕ, Function.Bijective
    fun (s : S.obj (op ⦋n + 1⦌)) (i : Fin (n + 1)) => (S.map (mkOfSucc i).op).hom s

/-- In the discrete space of a group every path is constant. -/
theorem eq_of_joined_D {M : AddCommGrpCat.{0}}
    (a b : TopCat.toDeltaGenerated.obj (TopCat.discrete.obj M)) (h : Joined a b) : a = b :=
  MonoidalSanity.eq_of_joined_discrete (Y := M) a b h

/-- A levelwise discrete simplicial abelian group satisfying `GSegal` is a Segal space. -/
theorem isSegalSpace_of_gSegal (S : SimplexCategoryᵒᵖ ⥤ AddCommGrpCat.{0}) (h : GSegal S) :
    SimplicialObject.IsSegalSpace (S ⋙ forget AddCommGrpCat ⋙ TopCat.discrete ⋙
      TopCat.toDeltaGenerated ⋙ DeltaGenerated.deltaGeneratedToTop) := by
  have h0 := h.1
  intro n
  refine MonoidalSanity.weq_of_bijective _ (fun a b hab => ?_) ⟨fun s s' e => ?_, fun e => ?_⟩
  · have hab' := hab.map (DeltaGenerated.coreflectorAdjunction.counit.app
      (TopCat.of _)).hom.continuous
    refine Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun i => ContinuousMap.ext
      fun t => Subsingleton.elim (α := S.obj (op ⦋0⦌)) _ _))
    exact eq_of_joined_D (M := S.obj (op ⦋1⦌)) _ _ (hab'.map ((continuous_apply i).comp
      (continuous_fst.comp continuous_subtype_val)))
  · exact (h.2 n).1 (funext fun i => congrArg (fun e => e.1.1 i) e)
  · obtain ⟨s, hs⟩ := (h.2 n).2 e.1.1
    refine ⟨s, Subtype.ext (Prod.ext hs (funext fun i => ContinuousMap.ext
      fun t => Subsingleton.elim (α := S.obj (op ⦋0⦌)) _ _))⟩

/-- Applying `B(-)_c` levelwise preserves the group Segal condition. -/
theorem gSegal_bar_const (c : SimplexCategoryᵒᵖ) (S : SimplexCategoryᵒᵖ ⥤ AddCommGrpCat.{0})
    (h : GSegal S) : GSegal (Functor.prod' ((Functor.const _).obj c) S ⋙ bar) := by
  have h0 := h.1
  refine ⟨subsingleton_bar (M := S.obj (op ⦋0⦌)) (Or.inr h0), fun n => ⟨fun q q' e => ?_,
    fun e => ?_⟩⟩
  · obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨f', rfl⟩ := QuotientAddGroup.mk_surjective q'
    refine (mk_eq_mk_iff f f').2 fun a b => (h.2 n).1 (funext fun i => ?_)
    have e' := (mk_eq_mk_iff _ _).1 (congrFun e i) a b
    change (S.map (mkOfSucc i).op).hom (-f a + f' a) = (S.map (mkOfSucc i).op).hom (-f b + f' b)
    rw [map_add, map_neg, map_add, map_neg]
    exact e'
  · choose r hr using fun i => QuotientAddGroup.mk_surjective (e i)
    choose f hf using fun a => (h.2 n).2 (fun i => r i a)
    refine ⟨QuotientAddGroup.mk f, funext fun i => ?_⟩
    rw [← hr i]
    exact congrArg QuotientAddGroup.mk (funext fun a => congrFun (hf a) i)

/-- The bar construction `[c] ↦ B(M)_c` satisfies the group Segal condition. -/
theorem gSegal_bar_fst (M : AddCommGrpCat.{0}) :
    GSegal (Functor.prod' (𝟭 _) ((Functor.const _).obj M) ⋙ bar) := by
  refine ⟨subsingleton_bar (c := 0) (M := M) (Or.inl rfl), fun n => ⟨fun q q' e => ?_,
    fun e => ?_⟩⟩
  · obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨f', rfl⟩ := QuotientAddGroup.mk_surjective q'
    have hd : ∀ i : Fin (n + 1), -f i.castSucc + f' i.castSucc = -f i.succ + f' i.succ := by
      intro i
      have e' := (mk_eq_mk_iff _ _).1 (congrFun e i) 0 1
      change -f ((mkOfSucc i).toOrderHom 0) + f' ((mkOfSucc i).toOrderHom 0) =
        -f ((mkOfSucc i).toOrderHom 1) + f' ((mkOfSucc i).toOrderHom 1) at e'
      rwa [mkOfSucc_homToOrderHom_zero, mkOfSucc_homToOrderHom_one] at e'
    have hc : ∀ a : Fin (n + 2), -f a + f' a = -f 0 + f' 0 := fun a => by
      induction a using Fin.induction with
      | zero => rfl
      | succ i ih => exact (hd i).symm.trans ih
    exact (mk_eq_mk_iff f f').2 fun a b => (hc a).trans (hc b).symm
  · have hs : ∀ i, ∃ g : Fin 2 → M,
        (QuotientAddGroup.mk g : (Fin 2 → M) ⧸ constSub 1 M) = e i :=
      fun i => QuotientAddGroup.mk_surjective (e i)
    choose r hr using hs
    let f : Fin (n + 2) → M := fun a => Fin.induction (motive := fun _ => M) 0
      (fun i x => x + (-r i 0 + r i 1)) a
    refine ⟨QuotientAddGroup.mk f, funext fun i => ?_⟩
    rw [← hr i]
    refine (mk_eq_mk_iff _ _).2 ?_
    have key : ∀ a : Fin 2, -f ((mkOfSucc i).toOrderHom a) + r i a = -f i.castSucc + r i 0 := by
      intro a
      rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a, rfl⟩
      · rw [mkOfSucc_homToOrderHom_zero]
      · obtain rfl := Fin.fin_one_eq_zero a
        change -f ((mkOfSucc i).toOrderHom 1) + r i 1 = _
        rw [mkOfSucc_homToOrderHom_one]
        simp only [f, Fin.induction_succ]
        abel
    exact fun a b => (key a).trans (key b).symm

/-- `B^N A` satisfies the group Segal condition in every direction. -/
theorem gSegal_T (A : Type) [AddCommGroup A] (N : ℕ) :
    ∀ (p : Fin N) (G : Fin N → (SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ))
      (c : Fin N → SimplexCategoryᵒᵖ), G p = 𝟭 _ →
        (∀ j, j ≠ p → G j = (Functor.const _).obj (c j)) → GSegal (Functor.pi' G ⋙ T A N) := by
  induction N with
  | zero => exact fun p => p.elim0
  | succ N ih =>
    intro p G c hp hc
    have e : Functor.pi' G ⋙ T A (N + 1) =
        Functor.prod' (G 0) (Functor.pi' (fun j => G j.succ) ⋙ T A N) ⋙ bar := rfl
    rw [e]
    rcases Fin.eq_zero_or_eq_succ p with rfl | ⟨p, rfl⟩
    · have e' : (fun j : Fin N => G j.succ) = fun j => (Functor.const _).obj (c j.succ) :=
        funext fun j => hc _ (Fin.succ_ne_zero j)
      have e'' : Functor.pi' (fun j : Fin N => (Functor.const SimplexCategoryᵒᵖ).obj (c j.succ)) ⋙
          T A N = (Functor.const _).obj ((T A N).obj fun j => c j.succ) :=
        CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => by
          simp only [Functor.const_obj_map]
          exact (T A N).map_id _
      rw [hp, e', e'']
      exact gSegal_bar_fst _
    · rw [hc 0 (Fin.succ_ne_zero p).symm]
      exact gSegal_bar_const _ _ (ih p (fun j => G j.succ) (fun j => c j.succ) hp
        fun j hj => hc _ fun h => hj (Fin.succ_injective _ h))

/-- The multi-index of a `(0)`-slice in direction `p` has `[0]` at `p`. -/
theorem len_slice {N : ℕ} (p : Fin N) (k m : Fin N → SimplexCategoryᵒᵖ) :
    ((Functor.pi' (fun j => if j < p then (Functor.const (Fin N → SimplexCategoryᵒᵖ)).obj (k j)
      else if j = p then (Functor.const _).obj (op ⦋0⦌) else
        Pi.eval (fun _ => SimplexCategoryᵒᵖ) j)).obj m p).unop.len = 0 := by
  simp

/-- A map between one-point Delta-generated spaces is an isomorphism. -/
theorem isIso_of_subsingleton {X Y : DeltaGenerated.{0}} (f : X ⟶ Y) (hX : ∀ a b : X, a = b)
    (hY : ∀ a b : Y, a = b) (x : X) : IsIso f :=
  ⟨⟨ObjectProperty.homMk (TopCat.ofHom ⟨fun _ => x, continuous_const⟩),
    by ext a; exact hX _ _, by ext a; exact hY _ _⟩⟩

/-- The Delta-generated coreflection of a discrete space is discrete. -/
theorem discreteTopology_D (M : Type) :
    DiscreteTopology (TopCat.toDeltaGenerated.obj (TopCat.discrete.obj M)) :=
  ⟨le_bot_iff.1 TopologicalSpace.generatedBy_le⟩

/-- The direction-`p` slice of `B^N A` at `k`, as a simplicial abelian group. -/
abbrev dirSlice (A : Type) [AddCommGroup A] {N : ℕ} (p : Fin N) (k : Fin N → SimplexCategoryᵒᵖ) :
    SimplexCategoryᵒᵖ ⥤ AddCommGrpCat.{0} :=
  Functor.pi' (fun j => if j = p then 𝟭 _ else (Functor.const _).obj (k j)) ⋙ T A N

/-- `B^N A` is a point on every `(0)`-slice in direction `p`. -/
theorem subsingleton_slice (A : Type) [AddCommGroup A] {N : ℕ} (p : Fin N)
    (k m : Fin N → SimplexCategoryᵒᵖ) :
    Subsingleton ((T A N).obj ((Functor.pi' (fun j => if j < p then
      (Functor.const (Fin N → SimplexCategoryᵒᵖ)).obj (k j) else if j = p then
        (Functor.const _).obj (op ⦋0⦌) else Pi.eval (fun _ => SimplexCategoryᵒᵖ) j)).obj m)) :=
  subsingleton_T A N _ p (len_slice p k m)

/-- `B^N A` is an N-fold Segal space. -/
theorem isSegalSpace_D (A : Type) [AddCommGroup A] (N : ℕ) : IsSegalSpace (D A N) := by
  refine ⟨fun p k => ?_, fun p k k' => ?_⟩
  · exact isSegalSpace_of_gSegal (dirSlice A p k)
      (gSegal_T A N p _ k (if_pos rfl) fun j hj => if_neg hj)
  · exact MonoidalSanity.weq_of_subsingleton _ (subsingleton_slice A p k _).elim
      (subsingleton_slice A p k k').elim (0 : (T A N).obj _)

/-- `B^N A` is N-hybrid: (SC) in every direction. -/
theorem isHybrid_D (A : Type) [AddCommGroup A] (N m : ℕ) (hm : N ≤ m) : IsHybrid m (D A N) :=
  ⟨isSegalSpace_D A N, fun p hp => absurd p.isLt (by omega), fun p _ k =>
    ⟨fun a b _ => isIso_of_subsingleton _ (subsingleton_slice A p k a).elim
      (subsingleton_slice A p k b).elim (0 : (T A N).obj _),
     fun _ => discreteTopology_D _⟩⟩

/-- `B^{N+1} A` is connected at `0`. -/
theorem isConnectedSegalSpace_D (A : Type) [AddCommGroup A] (N : ℕ) :
    IsConnectedSegalSpace (D A (N + 1)) (0 : (T A (N + 1)).obj _) :=
  ⟨isSegalSpace_D A (N + 1), fun _ => MonoidalSanity.weq_of_subsingleton _
    (fun _ _ => Subsingleton.elim (α := PUnit) _ _)
    (subsingleton_T A (N + 1) _ 0 rfl).elim PUnit.unit⟩

/-- The basepoint `0 ∈ (B^{N+1} A)_{0,…,0}`. -/
def bp (A : Type) [AddCommGroup A] (N : ℕ) : (D A (N + 1)).obj fun _ => op ⦋0⦌ :=
  (0 : (T A (N + 1)).obj fun _ => op ⦋0⦌)

/-- `B^{N+1} A` is a point in degree `(0, k)`. -/
theorem level_zero_eq (A : Type) [AddCommGroup A] {N : ℕ} (k : Fin N → SimplexCategoryᵒᵖ)
    (u v : (level (D A (N + 1)) 0).obj k) : u = v :=
  (subsingleton_T A (N + 1) _ 0 rfl).elim u v

/-- The loop `(1, [(0, a)], 1)` of `B^{N+1} A` at `0` with edge `a ∈ B^N A`. -/
def loopOf (A : Type) [AddCommGroup A] {N : ℕ} (k : Fin N → SimplexCategoryᵒᵖ)
    (a : (T A N).obj k) : homSpace (D A (N + 1)) (bp A N) (bp A N) k :=
  ⟨(ContinuousMap.const _ (degen _ _ k),
    (QuotientAddGroup.mk ![0, a] : (Fin 2 → (T A N).obj k) ⧸ constSub 1 _),
    ContinuousMap.const _ (degen _ _ k)), rfl, level_zero_eq A k _ _, level_zero_eq A k _ _, rfl⟩

/-- Points of `Hom(0, 0)_k` are determined by their edge. -/
theorem homSpace_ext (A : Type) [AddCommGroup A] {N : ℕ} {k : Fin N → SimplexCategoryᵒᵖ}
    (p q : homSpace (D A (N + 1)) (bp A N) (bp A N) k) (h : p.1.2.1 = q.1.2.1) :
    p = q :=
  Subtype.ext (Prod.ext (ContinuousMap.ext fun _ => level_zero_eq A k _ _)
    (Prod.ext h (ContinuousMap.ext fun _ => level_zero_eq A k _ _)))

/-- The comparison `B^N A → Ω_0 B^{N+1} A`, `a ↦ (1, [(0, a)], 1)`. -/
def toLooping (A : Type) [AddCommGroup A] (N : ℕ) :
    D A N ⟶ looping (D A (N + 1)) (bp A N) where
  app k := TopCat.toDeltaGenerated.map
    (@TopCat.ofHom ((T A N).obj k) _ ⊥ _ (@ContinuousMap.mk _ _ ⊥ _ (loopOf A k) continuous_bot))
  naturality k k' φ := by
    ext a
    refine homSpace_ext A _ _ (congrArg QuotientAddGroup.mk (funext fun x => ?_))
    rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨x, rfl⟩
    · exact (((T A N).map φ).hom.map_zero).symm
    · obtain rfl := Fin.fin_one_eq_zero x
      rfl

/-- `B^N A → Ω_0 B^{N+1} A` is a levelwise weak homotopy equivalence. -/
theorem toLooping_weq (A : Type) [AddCommGroup A] (N : ℕ) :
    levelwiseWeakEquivalences N (toLooping A N) := fun k => by
  refine MonoidalSanity.weq_of_bijective _ (fun p q hpq => ?_) ⟨fun a b e => ?_, fun p => ?_⟩
  · have h' := hpq.map (DeltaGenerated.coreflectorAdjunction.counit.app
      (TopCat.of (homSpace (D A (N + 1)) (bp A N) (bp A N) k))).hom.continuous
    exact homSpace_ext A _ _ (eq_of_joined_D (M := (T A (N + 1)).obj _) _ _
      (h'.map (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))))
  · have e' : loopOf A k a = loopOf A k b := e
    have h0 : (QuotientAddGroup.mk (![0, a] : Fin 2 → (T A N).obj k) :
        (Fin 2 → (T A N).obj k) ⧸ constSub 1 _) =
          QuotientAddGroup.mk (![0, b] : Fin 2 → (T A N).obj k) := congrArg (fun p => p.1.2.1) e'
    have h := (mk_eq_mk_iff _ _).1 h0 0 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_zero, zero_add] at h
    exact (neg_add_eq_zero (G := (T A N).obj k)).1 h.symm
  · obtain ⟨g, hg⟩ : ∃ g : Fin 2 → (T A N).obj k,
        (QuotientAddGroup.mk g : (Fin 2 → (T A N).obj k) ⧸ constSub 1 _) =
          (p : homSpace (D A (N + 1)) (bp A N) (bp A N) k).1.2.1 :=
      QuotientAddGroup.mk_surjective _
    refine ⟨-g 0 + g 1, homSpace_ext A _ _ ?_⟩
    show (QuotientAddGroup.mk (![0, -g 0 + g 1] : Fin 2 → (T A N).obj k) :
      (Fin 2 → (T A N).obj k) ⧸ constSub 1 _) = _
    rw [← hg]
    refine (mk_eq_mk_iff _ _).2 fun a b => ?_
    have key : ∀ x : Fin 2, -((![0, -g 0 + g 1] : Fin 2 → (T A N).obj k) x) + g x = g 0 :=
      fun x => by
        rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨x, rfl⟩
        · rw [Matrix.cons_val_zero, neg_zero, zero_add]
        · obtain rfl := Fin.fin_one_eq_zero x
          rw [Fin.succ_zero_eq_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          abel
    exact (key a).trans (key b).symm

/-- The Eilenberg–MacLane tower: the discrete abelian group `A` (a 0-fold Segal space) with
its symmetric monoidal structure, deloopings `X^(i+1) = B^{i+1} A` pointed at `0`. -/
def emTower (A : Type) [AddCommGroup A] : SymmetricMonoidalStructure (D A 0) where
  delooping i := D A (0 + i + 1)
  basepoint i := bp A (0 + i)
  isMonoidal i := ⟨isHybrid_D A _ (i + 1) (by omega), isConnectedSegalSpace_D A (0 + i)⟩
  loopingIso := Localization.isoOfHom _ _ (toLooping A 0) (toLooping_weq A 0)
  loopingIsoSucc i := Localization.isoOfHom _ _ (toLooping A (0 + i + 1))
    (toLooping_weq A (0 + i + 1))

/-- The symmetric monoidal structure on the discrete space `ℤ/2`: the E∞-space `ℤ/2` with its
Eilenberg–MacLane deloopings `B^{i+1}(ℤ/2)` (iterated bar constructions, levelwise discrete).
Catalogue: qt-def-symmetric-monoidal-category-4. -/
def symmetricMonoidalStructure_bZ2 : SymmetricMonoidalStructure (D (ZMod 2) 0) :=
  emTower (ZMod 2)

/-- Non-degeneracy: the underlying space of the model is `ℤ/2`, two points. -/
def underlying_equiv_zmod2 : (D (ZMod 2) 0).obj (fun _ => op ⦋0⦌) ≃ ZMod 2 :=
  Equiv.refl _

/-- Non-degeneracy: the first delooping has two 1-morphisms `[(0, 0)] ≠ [(0, 1)]`. -/
theorem loop_ne : (QuotientAddGroup.mk ![0, 0] : (Fin 2 → ZMod 2) ⧸ constSub 1 (ZMod 2)) ≠
    QuotientAddGroup.mk ![0, 1] := fun h => by
  have := (mk_eq_mk_iff _ _).1 h 0 1
  simp at this

end QT.Witnesses.AlgebraicTopology.SimplicialSpace.NFoldSegal.SymmetricMonoidal

