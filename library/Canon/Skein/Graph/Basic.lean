import Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Data.Set.Card
import Mathlib.Topology.Constructions
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Path

universe u

open unitInterval

namespace Skein

structure SikoraGraph where
  V : Type
  E : Type
  L : Type
  [finite_V : Finite V]
  [finite_E : Finite E]
  [finite_L : Finite L]
  src : E → V
  tgt : E → V
  incidenceIndex : E × Bool → ℕ
  incidenceIndex_bijOn : ∀ v, Set.BijOn incidenceIndex {h | (bif h.2 then tgt h.1 else src h.1) = v}
    (Set.Icc 1 (Set.ncard {h : E × Bool | (bif h.2 then tgt h.1 else src h.1) = v}))

namespace SikoraGraph

attribute [instance] finite_V finite_E finite_L

variable (D D' : SikoraGraph)

def vertexOf (h : D.E × Bool) : D.V := bif h.2 then D.tgt h.1 else D.src h.1

instance : TopologicalSpace D.V := ⊥

instance : TopologicalSpace D.E := ⊥

instance : TopologicalSpace D.L := ⊥

instance : DiscreteTopology D.V := ⟨rfl⟩

instance : DiscreteTopology D.E := ⟨rfl⟩

instance : DiscreteTopology D.L := ⟨rfl⟩

abbrev Cells : Type := D.V ⊕ (D.E × I) ⊕ (D.L × I)

inductive Glue : D.Cells → D.Cells → Prop
  | src (e : D.E) : Glue (.inr (.inl (e, 0))) (.inl (D.src e))
  | tgt (e : D.E) : Glue (.inr (.inl (e, 1))) (.inl (D.tgt e))
  | loop (l : D.L) : Glue (.inr (.inr (l, 0))) (.inr (.inr (l, 1)))

abbrev Realization : Type := Quot D.Glue

def vertex (v : D.V) : D.Realization := Quot.mk _ (.inl v)

variable {D D'} in
def liftCells {Y : Type u} [TopologicalSpace Y] (f : C(D.Cells, Y))
    (hf : ∀ a b, D.Glue a b → f a = f b) : C(D.Realization, Y) :=
  ⟨Quot.lift f hf, continuous_quot_lift hf f.continuous⟩

structure Iso where
  V : D.V ≃ D'.V
  E : D.E ≃ D'.E
  L : D.L ≃ D'.L
  src_comm : ∀ e, D'.src (E e) = V (D.src e)
  tgt_comm : ∀ e, D'.tgt (E e) = V (D.tgt e)
  index_comm : ∀ h, D'.incidenceIndex (E h.1, h.2) = D.incidenceIndex h

variable {D D'} in
def Iso.realize (φ : Iso D D') : C(D.Realization, D'.Realization) :=
  liftCells ⟨Quot.mk _ ∘ Sum.map φ.V (Sum.map (Prod.map φ.E id) (Prod.map φ.L id)),
    continuous_quot_mk.comp (continuous_of_discreteTopology.sumMap
      ((continuous_of_discreteTopology.prodMap continuous_id).sumMap
        (continuous_of_discreteTopology.prodMap continuous_id)))⟩ fun _ _ h ↦ by
    cases h with
    | src e => exact Quot.sound (show D'.Glue (.inr (.inl (φ.E e, 0))) (.inl (φ.V (D.src e))) by
        rw [← φ.src_comm]; exact .src _)
    | tgt e => exact Quot.sound (show D'.Glue (.inr (.inl (φ.E e, 1))) (.inl (φ.V (D.tgt e))) by
        rw [← φ.tgt_comm]; exact .tgt _)
    | loop l => exact Quot.sound (Glue.loop (φ.L l))

def IsSource (n : ℕ) (v : D.V) : Prop := Set.ncard {e | D.src e = v} = n ∧ ∀ e, D.tgt e ≠ v

def IsSink (n : ℕ) (v : D.V) : Prop := Set.ncard {e | D.tgt e = v} = n ∧ ∀ e, D.src e ≠ v

def IsGn (n : ℕ) : Prop := ∀ v, D.IsSource n v ∨ D.IsSink n v

def Gn (n : ℕ) : Type 1 := Quot fun D D' : {D : SikoraGraph // D.IsGn n} ↦ Nonempty (Iso D.1 D'.1)

structure IsGnPrime (n : ℕ) (s t : D.V) : Prop where
  source : D.IsSource 1 s
  sink : D.IsSink 1 t
  source_unique : ∀ v, D.IsSource 1 v → v = s
  sink_unique : ∀ v, D.IsSink 1 v → v = t
  other : ∀ v, v ≠ s → v ≠ t → D.IsSource n v ∨ D.IsSink n v

def ofSubsingleton (V E L : Type) [Finite V] [Finite E] [Finite L] (src tgt : E → V)
    (h : ∀ v, {h : E × Bool | (bif h.2 then tgt h.1 else src h.1) = v}.Subsingleton) :
    SikoraGraph where
  V := V
  E := E
  L := L
  src := src
  tgt := tgt
  incidenceIndex _ := 1
  incidenceIndex_bijOn v := by
    rcases (h v).eq_empty_or_singleton with hv | ⟨a, hv⟩ <;> rw [hv] <;>
      simp only [Set.ncard_empty, nonpos_iff_eq_zero, one_ne_zero, not_false_eq_true,
        Set.Icc_eq_empty, Set.bijOn_empty_iff_left, Set.ncard_singleton, Set.Icc_self,
        Set.bijOn_singleton]

def empty : SikoraGraph := ofSubsingleton Empty Empty Empty Empty.elim Empty.elim fun v ↦ v.elim

def circle : SikoraGraph := ofSubsingleton Empty Empty Unit Empty.elim Empty.elim fun v ↦ v.elim

def interval : SikoraGraph := ofSubsingleton Bool Unit Empty (fun _ ↦ false) (fun _ ↦ true)
  fun _ ⟨_, a⟩ ha ⟨_, b⟩ hb ↦ by
    cases a <;> cases b
    · simp_all only [Bool.cond_false_right, Bool.and_true, Set.mem_ofPred_eq, Bool.false_eq]
    · simp_all only [Bool.cond_false_right, Bool.and_true, Set.mem_ofPred_eq, Bool.false_eq,
        Bool.true_eq_false]
    · simp_all only [Bool.cond_false_right, Bool.and_true, Set.mem_ofPred_eq, Bool.true_eq,
        Bool.false_eq_true]
    · simp_all only [Bool.cond_false_right, Bool.and_true, Set.mem_ofPred_eq, Bool.true_eq]

def intervalCircle : SikoraGraph := ofSubsingleton Bool Unit Unit (fun _ ↦ false) (fun _ ↦ true)
  fun _ ⟨_, a⟩ ha ⟨_, b⟩ hb ↦ by
    cases a <;> cases b
    · simp_all only [Bool.cond_false_right, Bool.and_true, Set.mem_ofPred_eq, Bool.false_eq]
    · simp_all only [Bool.cond_false_right, Bool.and_true, Set.mem_ofPred_eq, Bool.false_eq,
        Bool.true_eq_false]
    · simp_all only [Bool.cond_false_right, Bool.and_true, Set.mem_ofPred_eq, Bool.true_eq,
        Bool.false_eq_true]
    · simp_all only [Bool.cond_false_right, Bool.and_true, Set.mem_ofPred_eq, Bool.true_eq]

def coupon {n : ℕ} (perm : Equiv.Perm (Fin n)) : SikoraGraph :=
  ofSubsingleton (Fin n ⊕ Fin n) (Fin n) Empty Sum.inl (Sum.inr ∘ perm)
    fun _ ⟨_, a⟩ ha ⟨_, b⟩ hb ↦ by
      cases a <;> cases b <;>
        (subst ha; simp_all only [Function.comp_apply, cond_false, cond_true, Set.mem_ofPred_eq,
          Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, EmbeddingLike.apply_eq_iff_eq])

abbrev DiscCylinder : Type := Metric.closedBall (0 : ℂ) 1 × I

noncomputable def couponPoint {n : ℕ} (i : Fin n) : Metric.closedBall (0 : ℂ) 1 :=
  ⟨(((i : ℝ) + 1) / (n + 1) : ℝ), by
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), div_le_one (by positivity)]
    exact add_le_add_left (by exact_mod_cast i.isLt.le) 1⟩

noncomputable def discSegment :
    C((Metric.closedBall (0 : ℂ) 1 × Metric.closedBall (0 : ℂ) 1) × I,
      Metric.closedBall (0 : ℂ) 1) :=
  ⟨fun x ↦ ⟨(1 - (x.2 : ℝ)) • (x.1.1 : ℂ) + (x.2 : ℝ) • (x.1.2 : ℂ),
    convex_closedBall 0 1 x.1.1.2 x.1.2.2 (sub_nonneg.2 x.2.2.2) x.2.2.1 (sub_add_cancel 1 _)⟩,
    Continuous.subtype_mk (Continuous.add
      ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
        (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)))
      ((continuous_subtype_val.comp continuous_snd).smul
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))) _⟩

noncomputable def couponMap {n : ℕ} (perm : Equiv.Perm (Fin n)) :
    C((coupon perm).Realization, DiscCylinder) :=
  liftCells (D := coupon perm)
    ⟨Sum.elim (Sum.elim (fun i ↦ (couponPoint i, 0)) fun j ↦ (couponPoint j, 1))
      (Sum.elim (fun a : (coupon perm).E × I ↦
          (discSegment ((couponPoint a.1, couponPoint (perm a.1)), a.2), a.2))
        fun a ↦ a.1.elim),
      continuous_of_discreteTopology.sumElim
        (((discSegment.continuous.comp (((continuous_of_discreteTopology
          (f := fun e : (coupon perm).E ↦ (couponPoint e, couponPoint (perm e)))).comp
            continuous_fst).prodMk continuous_snd)).prodMk continuous_snd).sumElim
          (continuous_of_discreteTopology.comp continuous_fst))⟩ fun _ _ h ↦ by
    cases h with
    | src e => exact Prod.ext (Subtype.ext (show (1 - ((0 : I) : ℝ)) • (couponPoint e : ℂ) +
        ((0 : I) : ℝ) • (couponPoint (perm e) : ℂ) = couponPoint e by
          simp only [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero])) rfl
    | tgt e => exact Prod.ext (Subtype.ext (show (1 - ((1 : I) : ℝ)) • (couponPoint e : ℂ) +
        ((1 : I) : ℝ) • (couponPoint (perm e) : ℂ) = couponPoint (perm e) by
          simp only [Set.Icc.coe_one, sub_self, one_smul, zero_smul, zero_add])) rfl
    | loop l => exact l.elim

end SikoraGraph

open SikoraGraph

variable (X : Type u) [TopologicalSpace X]

structure GraphRep (n : ℕ) where
  graph : SikoraGraph
  isGn : graph.IsGn n
  map : C(graph.Realization, X)

def GraphIn (n : ℕ) : Type (max 1 u) :=
  Quot fun f g : GraphRep X n ↦ ∃ φ : Iso f.graph g.graph, (g.map.comp φ.realize).Homotopic f.map

structure RelGraphRep (x₀ : X) (n : ℕ) where
  graph : SikoraGraph
  s : graph.V
  t : graph.V
  isGnPrime : graph.IsGnPrime n s t
  map : C(graph.Realization, X × I)
  map_s : map (graph.vertex s) = (x₀, 0)
  map_t : map (graph.vertex t) = (x₀, 1)

def RelGraphIn (x₀ : X) (n : ℕ) : Type (max 1 u) :=
  Quot fun f g : RelGraphRep X x₀ n ↦ ∃ φ : Iso f.graph g.graph,
    (g.map.comp φ.realize).HomotopicRel f.map {f.graph.vertex f.s, f.graph.vertex f.t}

variable {X}

def SikoraGraph.circleLoopMap {x₀ : X} (p : Path x₀ x₀) : C(circle.Realization, X) :=
  liftCells ⟨Sum.elim Empty.elim (Sum.elim (fun a ↦ a.1.elim) fun a ↦ p a.2),
    continuous_of_discreteTopology.sumElim ((continuous_of_discreteTopology.comp
      continuous_fst).sumElim (p.continuous.comp continuous_snd))⟩ fun _ _ h ↦ by
    cases h with
    | src e => exact e.elim
    | tgt e => exact e.elim
    | loop l => exact p.source.trans p.target.symm

noncomputable def loopGraph {x₀ : X} (n : ℕ) (γ : FundamentalGroup.Concat X x₀) : GraphIn X n :=
  Quot.mk _ ⟨circle, fun v ↦ v.elim,
    circleLoopMap
      (Quotient.out (s := Path.Homotopic.setoid x₀ x₀) (FundamentalGroup.toPath γ.unop))⟩

noncomputable def edgeGraph {x₀ : X} (n : ℕ) (γ : FundamentalGroup.Concat X x₀) :
    RelGraphIn X x₀ n :=
  let p := Quotient.out (s := Path.Homotopic.setoid x₀ x₀) (FundamentalGroup.toPath γ.unop)
  Quot.mk _ ⟨interval, false, true, by
      constructor <;> (try intro v) <;> (try cases v) <;>
        simp only [IsSource, IsSink, interval, ofSubsingleton, Set.ofPred_true, Set.ofPred_false,
          Set.ncard_univ, Set.ncard_empty, Nat.card_eq_fintype_card, Fintype.card_unique, ne_eq,
          Bool.true_eq_false, Bool.false_eq_true, not_false_eq_true, not_true_eq_false,
          implies_true, and_self, imp_self, zero_ne_one, forall_const, and_true, and_false,
          or_false, false_or, IsEmpty.forall_iff],
    liftCells (D := interval) ⟨Sum.elim (fun v ↦ (x₀, bif v then 1 else 0))
      (Sum.elim (fun a ↦ (p a.2, a.2)) fun a ↦ a.1.elim), continuous_of_discreteTopology.sumElim
        (((p.continuous.comp continuous_snd).prodMk continuous_snd).sumElim
          (continuous_of_discreteTopology.comp continuous_fst))⟩ fun _ _ h ↦ by
      cases h with
      | src e => exact Prod.ext p.source rfl
      | tgt e => exact Prod.ext p.target rfl
      | loop l => exact l.elim, rfl, rfl⟩

noncomputable def edgeLoopGraph {x₀ : X} (n : ℕ) (γ : FundamentalGroup.Concat X x₀) :
    RelGraphIn X x₀ n :=
  let p := Quotient.out (s := Path.Homotopic.setoid x₀ x₀) (FundamentalGroup.toPath γ.unop)
  let half : I := ⟨1 / 2, by constructor <;> norm_num⟩
  Quot.mk _ ⟨intervalCircle, false, true, by
      constructor <;> (try intro v) <;> (try cases v) <;>
        simp only [IsSource, IsSink, intervalCircle, ofSubsingleton, Set.ofPred_true,
          Set.ofPred_false, Set.ncard_univ, Set.ncard_empty, Nat.card_eq_fintype_card,
          Fintype.card_unique, ne_eq, Bool.true_eq_false, Bool.false_eq_true, not_false_eq_true,
          not_true_eq_false, implies_true, and_self, imp_self, zero_ne_one, forall_const, and_true,
          and_false, or_false, false_or, IsEmpty.forall_iff],
    liftCells (D := intervalCircle) ⟨Sum.elim (fun v ↦ (x₀, bif v then 1 else 0))
      (Sum.elim (fun a ↦ (x₀, a.2)) fun a ↦ (p a.2, half)), continuous_of_discreteTopology.sumElim
        ((continuous_const.prodMk continuous_snd).sumElim
          ((p.continuous.comp continuous_snd).prodMk continuous_const))⟩ fun _ _ h ↦ by
      cases h with
      | src e => rfl
      | tgt e => rfl
      | loop l => exact Prod.ext (p.source.trans p.target.symm) rfl, rfl, rfl⟩

end Skein
